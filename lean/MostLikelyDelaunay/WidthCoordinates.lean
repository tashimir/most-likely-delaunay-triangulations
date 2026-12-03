-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CoordinateWidth
import MostLikelyDelaunay.GeometryFieldTests

namespace MostLikelyDelaunay.WidthCoordinates
open GridCurves RationalClearanceBits StabilityPrecision

private theorem magnitude {p : ℚ} {B : ℕ} (h : bounded p B) : |p|≤(2:ℚ)^B := by
  have hd : (1:ℚ)≤p.den := by exact_mod_cast p.pos
  calc
    |p| = |(p.num:ℚ)|/(p.den:ℚ) := by
      rw [←abs_of_pos (show (0:ℚ)<p.den by exact_mod_cast p.pos),←abs_div]
      simp only [Rat.num_div_den]
    _ ≤ |(p.num:ℚ)| := div_le_self (abs_nonneg _) hd
    _ ≤ (2:ℚ)^B := by
      rw [←Int.cast_abs]
      exact_mod_cast (show |p.num|≤((2^B:ℕ):ℤ) by
        rw [←Int.natCast_natAbs]
        exact_mod_cast (max_le_iff.mp h).1)

private theorem centre_height {p : ℚ} {z : ℤ} {B : ℕ}
    (input : bounded p B) (unit : |(z:ℚ)-p|≤1) : bounded (z:ℚ) (B+1) := by
  have hp := magnitude input
  have hz : |(z:ℚ)|≤(2:ℚ)^B+1 := by
    calc
      |(z:ℚ)| = |p+((z:ℚ)-p)| := by ring_nf
      _ ≤ |p|+|(z:ℚ)-p| := abs_add_le ..
      _ ≤ _ := add_le_add hp unit
  have h1 : (1:ℚ)≤2^B := one_le_pow₀ (by norm_num)
  rw [←Int.cast_abs] at hz
  have za : z.natAbs≤(2:ℕ)^(B+1) := by
    have step : (|z|:ℤ)≤((2^(B+1):ℕ):ℤ) := by
      exact_mod_cast (show ((|z|:ℤ):ℚ)≤2^(B+1) by rw [pow_succ];linarith)
    rw [←Int.natCast_natAbs] at step
    exact_mod_cast step
  simpa only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff]
    using And.intro za (Nat.one_le_two_pow (n:=B+1))

theorem field_offset (p : Point) (o : ℤ×ℤ) {θ : ℚ} {B : ℕ}
    (hp : pointBound p B) (field : bounded θ B)
    (unit : |(o.1:ℚ)-p.1|≤1 ∧ |(o.2:ℚ)-p.2|≤1) :
    pointBound (θ • (((o.1:ℚ),(o.2:ℚ))-p)) (3*B+2) := by
  have hx:=times_bound field (minus (centre_height hp.1 unit.1) hp.1)
  have hy:=times_bound field (minus (centre_height hp.2 unit.2) hp.2)
  simpa only [pointBound,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    show B+(B+1+B+1)=3*B+2 by omega] using And.intro hx hy

set_option maxHeartbeats 1000000 in

theorem polynomial_and_width {n B R T : ℕ} (base off : Fin n → Point) {τ : ℚ}
    (hp : ∀ i,pointBound (base i) B) (hd : ∀ i,pointBound (off i) (3*B+2))
    (tol : bounded τ T) :
    let σ := dyadic B R T
    let ys := List.ofFn (fun i => base i+σ • off i)
    let prog := StabilityJitterBits.code
    let L := 5*(4*B+3*exponent B R T+T+6*Nat.clog 2 (n+1)+13)+8
    (∀ p∈prog.val (ys,σ,τ),
      (LayoutCode.enc p.1).length≤L ∧ (LayoutCode.enc p.2).length≤L) ∧
    (∃ C k : ℕ,∀ zs : List Point,∀ s t : ℚ,
      FaceCost.width (prog.val (zs,s,t))+prog.cost (zs,s,t)≤C*(FaceCost.width (zs,s,t)+1)^k) := by
  dsimp only
  let σ:=dyadic B R T
  let H:=exponent B R T
  have hs : bounded σ H :=CoordinateWidth.scale_width B R T
  have hy (i : Fin n) : pointBound (base i+σ • off i) (4*B+H+3) := by
    have x:=plus (hp i).1 (times_bound hs (hd i).1)
    have y:=plus (hp i).2 (times_bound hs (hd i).2)
    rw [show 4*B+H+3=B+(H+(3*B+2))+1 by omega]
    exact ⟨x,y⟩
  constructor
  · intro p mem
    rw [StabilityJitterBits.value] at mem
    have listed : ∀ z∈List.ofFn (fun i=>base i+σ • off i),pointBound z (4*B+H+3) := by
      intro z hz
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz
      exact hy i
    have bound:=CoordinateWidth.centres listed hs tol p mem
    simp only [List.length_ofFn] at bound
    have hx:=SamplerLoop.enc_bounded bound.1
    have hy':=SamplerLoop.enc_bounded bound.2
    dsimp only [H] at *
    constructor <;> omega
  · exact StabilityJitterBits.polynomial_time

end MostLikelyDelaunay.WidthCoordinates
