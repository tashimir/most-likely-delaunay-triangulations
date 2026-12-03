-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SingleSchedule

namespace MostLikelyDelaunay.CapSize
open GridEdgeListProducer GridSparseLabels SingleSchedule CandidateTemplate Enumerated Probability

private def raise (q : FaceCost.P) : ℕ→FaceCost.P
  | 0 => .k 1
  | n+1 => .times (raise q n) q

private theorem evalRaise (q : FaceCost.P) (n x : ℕ) : (raise q n).atN x=q.atN x^n := by
  induction n with
  | zero => simp [raise,FaceCost.P.atN]
  | succ n ih => simp [raise,FaceCost.P.atN,ih,pow_succ]

theorem index_bound (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    let m:=Suitable.budget raw
    (bound F raw:ℝ) ≤ 4+(2*(F.a:ℝ)/F.c)^(F.exponent:ℝ)⁻¹*
      (2*((m:ℝ)+1))^((F.K:ℝ)/F.exponent) := by
  intro m
  rw [SingleSchedule.bound_eq F he hc]
  exact TailScales.polynomial_cutoff F.a F.K m (by exact_mod_cast he) (by exact_mod_cast hc)

private theorem rounded (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    let C:=⌈(2*(F.a:ℝ)/F.c)^(F.exponent:ℝ)⁻¹⌉₊
    let d:=⌈(F.K:ℝ)/F.exponent⌉₊
    bound F raw ≤ 4+C*(2*(Suitable.budget raw+1))^d := by
  intro C d
  let M:=Suitable.budget raw
  have powcmp : (2*((M:ℝ)+1))^((F.K:ℝ)/F.exponent) ≤ (2*((M:ℝ)+1))^d := by
    rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le (by linarith only [(Nat.cast_nonneg M : (0:ℝ)≤M)])
    exact Nat.le_ceil _
  have rc : (2*(F.a:ℝ)/F.c)^(F.exponent:ℝ)⁻¹ ≤ (C:ℝ) := Nat.le_ceil _
  have h := (index_bound F he hc raw).trans (add_le_add_right (mul_le_mul
    rc powcmp (by positivity) (Nat.cast_nonneg C)) 4)
  exact_mod_cast h

theorem exact_count {raw : List Arc} (A : Template raw) (b : ℕ) :
    count A b=(table b).length*(VisibilityOutline.centres A.D).length := by
  have ct : Fintype.card (Cells A.D)=(VisibilityOutline.centres A.D).length := by
    rw [show Fintype.card (Cells A.D)=Fintype.card (Sigma (Id A.D))+(encoded raw).length by
      simp [Cells]];exact cell_count A.D
  simp [count,Fintype.card_sigma,ct,Block]

theorem polynomial (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C d : ℕ,∀ raw : List Arc,∀ A : Template raw,
      let b:=bound F raw
      b+(table b).length+count A b ≤ C*(raw.length+1)^d := by
  let C:=⌈(2*(F.a:ℝ)/F.c)^(F.exponent:ℝ)⁻¹⌉₊
  let d:=⌈(F.K:ℝ)/F.exponent⌉₊
  let linear : FaceCost.P:=.plus (.times (.k 2) .var) (.k 1)
  let cells : FaceCost.P:=.times (.k 96643) (raise linear 3)
  let input : FaceCost.P:=.plus (.plus cells .var) (.k 1)
  let cap : FaceCost.P:=.plus (.k 4) (.times (.k C) (raise (.times (.k 2) (.plus input (.k 1))) d))
  let blocks : FaceCost.P:=.times (.k 13) (raise (.plus cap (.k 1)) 3)
  let total : FaceCost.P:=.plus (.plus cap blocks) (.times blocks cells)
  obtain ⟨a,k,upper⟩:=total.power
  refine ⟨a,k,fun raw A=>?_⟩
  intro b
  let n:=raw.length
  have c0 : 96643*((names raw).length+1)^3 ≤ cells.atN n := by
    dsimp only [cells,FaceCost.P.atN];rw [evalRaise]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (compact raw).2 1) 3)
  have m0 : Suitable.budget raw ≤ input.atN n := by
    unfold Suitable.budget
    exact Nat.add_le_add_right (Nat.add_le_add c0 (GridSparsePipeline.input_fits raw).2.2.le) 1
  have c1 : b≤cap.atN n := by
    dsimp only [cap,FaceCost.P.atN];rw [evalRaise]
    exact (rounded F he hc raw).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right m0 1)) d)) 4)
  have b1 : (table b).length≤blocks.atN n := by
    dsimp only [blocks,FaceCost.P.atN];rw [evalRaise]
    exact (size b).trans (Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left (Nat.add_le_add_right c1 1) 3))
  have M1 := Nat.mul_le_mul b1 (A.size.trans c0)
  rw [exact_count]
  exact (Nat.add_le_add (Nat.add_le_add c1 b1) M1).trans (upper n)

theorem polynomial_bits (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C d : ℕ,∀ raw : List Arc,∀ A : Template raw,
      let b:=bound F raw
      b+(table b).length+count A b ≤ C*(GridSparseLabelBits.inputBits raw+1)^d := by
  obtain ⟨C,d,h⟩:=polynomial F he hc
  exact ⟨C,d,fun raw A=>(h raw A).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (Nat.add_le_add_right (GridSparsePipeline.input_fits raw).1 1) d))⟩

theorem sites_le {raw : List Arc} (A : Template raw) (b : ℕ) :
    (Enumerated.sites raw b).length ≤ 8*count A b+4 := by
  classical
  let f (q : Σ _ : Block b, Cells A.D) := CellRealization.centre (cell A q.1 q.2).pos
  have sub : (S raw b).toFinset ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨q,hq⟩:=covers A b p hp
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩
  have n : (S raw b).toFinset.card≤count A b := by
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have B:=(spec A b).2.2.2.2.2.2.2
  exact B.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 n) 4)

theorem sites_polynomial_bits (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C d : ℕ,∀ raw : List Arc,Template raw →
      (Enumerated.sites raw (bound F raw)).length ≤ C*(GridSparseLabelBits.inputBits raw+1)^d := by
  obtain ⟨C,d,h⟩:=polynomial_bits F he hc
  refine ⟨8*C+4,d,fun raw A=>?_⟩
  have bounds:=h raw A
  have rest : count A (bound F raw)≤C*(GridSparseLabelBits.inputBits raw+1)^d :=
    (Nat.le_add_left ..).trans bounds
  have one : 1≤(GridSparseLabelBits.inputBits raw+1)^d := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ _ := sites_le A _
    _ ≤ 8*(C*(GridSparseLabelBits.inputBits raw+1)^d)+4 := by omega
    _ ≤ _ := by rw [add_mul,mul_assoc];omega

end MostLikelyDelaunay.CapSize
