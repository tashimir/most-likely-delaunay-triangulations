-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.CompletionBudget

open GridCurves RationalClearanceBits

def qbits (q : ℚ) : ℕ := 1+2*(q.num.natAbs.log2+1)+2*(q.den.log2+1)+2

def siteBits : List Point → ℕ
  | [] => 1
  | p::ps => 1+qbits p.1+qbits p.2+siteBits ps

def inputBits (ps cs : List Point) := siteBits ps + siteBits cs

theorem bounded_mono {q : ℚ} {B K : ℕ} (hq : bounded q B) (le : B ≤ K) :
    bounded q K := hq.trans (Nat.pow_le_pow_right (by decide : 0<2) le)

theorem point_mono {p : Point} {B K : ℕ} (hp : pointBound p B) (le : B ≤ K) :
    pointBound p K := ⟨bounded_mono hp.1 le,bounded_mono hp.2 le⟩

theorem qbits_bound (q : ℚ) : bounded q (qbits q) := by
  apply max_le
  · exact (Nat.lt_log2_self (n:=q.num.natAbs)).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold qbits; omega))
  · exact (Nat.lt_log2_self (n:=q.den)).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold qbits; omega))

theorem list_bound (ps : List Point) : ps.length ≤ siteBits ps ∧
    ∀ p∈ps, pointBound p (siteBits ps) := by
  induction ps with
  | nil => simp [siteBits]
  | cons a ps ih =>
    simp only [siteBits,List.length_cons,List.mem_cons]
    refine ⟨by omega,?_⟩
    rintro p (rfl|hp)
    · exact ⟨bounded_mono (qbits_bound _) (by omega),bounded_mono (qbits_bound _) (by omega)⟩
    · exact point_mono (ih.2 p hp) (by omega)

theorem encoded_width (ps cs : List Point) : FaceCost.width (ps,cs) ≤ 3*inputBits ps cs+1 := by
  have bound (xs : List Point) : FaceCost.width xs ≤ 3*siteBits xs := by
    induction xs with
    | nil => decide
    | cons p xs ih =>
      have hx := FaceCost.widthBound (qbits_bound p.1)
      have hy := FaceCost.widthBound (qbits_bound p.2)
      change FaceCost.width p.1+FaceCost.width p.2+1+1+FaceCost.width xs ≤
        3*(1+qbits p.1+qbits p.2+siteBits xs)
      have pos : 0 < qbits p.1 := by unfold qbits; omega
      omega
  have := bound ps; have := bound cs
  change FaceCost.width ps+FaceCost.width cs+1 ≤ 3*(siteBits ps+siteBits cs)+1
  omega

def numeral (a : ℕ) : List Bool :=
  let d := a.log2+1
  List.replicate d true ++ [false] ++ (List.range d).map (fun i => a.testBit i)

def rational (q : ℚ) : List Bool :=
  decide (q.num<0) :: (numeral q.num.natAbs ++ numeral q.den)

def tape : List Point → List Bool
  | [] => [false]
  | p::ps => true :: (rational p.1 ++ rational p.2 ++ tape ps)

theorem tape_length (ps : List Point) : (tape ps).length=siteBits ps := by
  have rat (q : ℚ) : (rational q).length=qbits q := by simp [rational,numeral,qbits]; omega
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [tape,siteBits,List.length_cons,List.length_append,rat,ih]; omega

theorem input_length (ps cs : List Point) : (tape ps ++ tape cs).length = inputBits ps cs := by
  simp [inputBits,tape_length]

theorem output_length (ps : List Point) : siteBits ps ≤ 8*FaceCost.width ps := by
  have scalar (q : ℚ) : qbits q ≤ 4*FaceCost.width q+3 := by
    have mono {u v : ℕ} (h : u≤v) : u.log2≤v.log2 := by
      by_cases hu : u=0
      · simp [hu]
      · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hu).trans h)
    have a := mono (le_max_left q.num.natAbs q.den)
    have b := mono (le_max_right q.num.natAbs q.den)
    change qbits q ≤ 4*((max q.num.natAbs q.den).log2+1)+3
    unfold qbits; omega
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have := scalar p.1; have := scalar p.2
    change 1+qbits p.1+qbits p.2+siteBits ps ≤ 8*(FaceCost.width p.1+FaceCost.width p.2+1+1+FaceCost.width ps)
    omega

end MostLikelyDelaunay.CompletionBudget
