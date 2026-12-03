-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullFixedLabels
import MostLikelyDelaunay.HullJitterBall

namespace MostLikelyDelaunay.HullAnchorMargins

open IncirclePolynomial HullGeometry HullFixedLabels HullJitterBall

private def pointZ (m : ℕ) : Anchor m → ℤ × ℤ
  | .inl i => (20*(i:ℤ), 20*(i:ℤ)*((i:ℤ)-m))
  | .inr false => (0,20*(m:ℤ)^2)
  | .inr true => (20*(m:ℤ),20*(m:ℤ)^2)

private theorem point_cast (m : ℕ) (i : Anchor m) :
    pos m i = (((pointZ m i).1:ℝ), ((pointZ m i).2:ℝ)) := by
  rcases i with i|b
  · simp [pos,lower,pointZ]
  · cases b <;> simp [pos,upperLeft,upperRight,pointZ]

private def det (a b c : ℤ × ℤ) :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem rot (a b c : ℤ × ℤ) : det a b c = det b c a := by unfold det; ring

private theorem three {m : ℕ} {i j k : Fin (m+1)} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    det (pointZ m (.inl i)) (pointZ m (.inl j)) (pointZ m (.inl k)) ≠ 0 := by
  have neq (a b : Fin (m+1)) (h : a≠b) : (a:ℤ) ≠ (b:ℤ) := by
    exact_mod_cast (show a.val ≠ b.val from fun e => h (Fin.ext e))
  have e : det (pointZ m (.inl i)) (pointZ m (.inl j)) (pointZ m (.inl k)) =
      400*((j:ℤ)-i)*((k:ℤ)-i)*((k:ℤ)-j) := by simp [det,pointZ]; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr (neq _ _ ij.symm)))
    (sub_ne_zero.mpr (neq _ _ ik.symm))) (sub_ne_zero.mpr (neq _ _ jk.symm))

private theorem two {m : ℕ} (hm : 0<m) {i j : Fin (m+1)} (ij : i≠j) (b : Bool) :
    det (pointZ m (.inl i)) (pointZ m (.inl j)) (pointZ m (.inr b)) ≠ 0 := by
  have ne : (j:ℤ) ≠ (i:ℤ) := by exact_mod_cast (show j.val ≠ i.val from fun e => ij (Fin.ext e).symm)
  have mp : 0 < (m:ℤ) := by exact_mod_cast hm
  have identity : det (pointZ m (.inl i)) (pointZ m (.inl j)) (pointZ m (.inr b)) =
      400*((j:ℤ)-i)*((m:ℤ)^2 + if b then ((m:ℤ)-i)*(m-j) else (i:ℤ)*j) := by
    cases b <;> simp [pointZ, det] <;> ring
  have hi : (i:ℤ) ≤ m := by exact_mod_cast (show i.val ≤ m from Nat.le_of_lt_succ i.isLt)
  have hj : (j:ℤ) ≤ m := by exact_mod_cast (show j.val ≤ m from Nat.le_of_lt_succ j.isLt)
  rw [identity]
  apply mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr ne))
  have nonneg : 0 ≤ (if b then ((m:ℤ)-i)*(m-j) else (i:ℤ)*j) := by
    cases b
    · simp; positivity
    · simpa using mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos mp) nonneg).ne'

private theorem one {m : ℕ} (hm : 0<m) (i : Fin (m+1)) (b c : Bool) (bc : b≠c) :
    det (pointZ m (.inr b)) (pointZ m (.inr c)) (pointZ m (.inl i)) ≠ 0 := by
  have mp : 0 < (m:ℤ) := by exact_mod_cast hm
  have hi : (i:ℤ) ≤ m := by exact_mod_cast (show i.val ≤ m from Nat.le_of_lt_succ i.isLt)
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤20*(i:ℤ) by positivity) (sub_nonpos.mpr hi)
  have y : 20*(i:ℤ)*((i:ℤ)-m)-20*(m:ℤ)^2 ≠ 0 := by nlinarith only [nonpos,sq_pos_of_pos mp]
  cases b <;> cases c <;> first | contradiction | simp [det,pointZ,y,hm.ne']

private theorem nonzero {m : ℕ} (hm : 0<m) (a b c : Anchor m) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    det (pointZ m a) (pointZ m b) (pointZ m c) ≠ 0 := by
  rcases a with i|i <;> rcases b with j|j <;> rcases c with k|k <;> simp_all only [ne_eq,Sum.inl.injEq,Sum.inr.injEq]
  · exact three ab ac bc
  · exact two hm ab k
  · rw [rot,rot]; exact two hm (Ne.symm ac) j
  · rw [rot]; exact one hm i j k bc
  · rw [rot]; exact two hm bc i
  · rw [rot,rot]; exact one hm j k i (Ne.symm ac)
  · exact one hm k i j ab
  · cases i <;> cases j <;> cases k <;> simp_all

theorem triple {m : ℕ} (hm : 0<m) (a b c : Anchor m) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    1 ≤ |orient (pos m a) (pos m b) (pos m c)| := by
  let k := det (pointZ m a) (pointZ m b) (pointZ m c)
  have nz : k ≠ 0 := nonzero hm a b c ab ac bc
  have posk : 0 < |k| := abs_pos.mpr nz
  have gap : (1:ℤ) ≤ |k| := by omega
  have id : orient (pos m a) (pos m b) (pos m c) = (k:ℝ) := by
    rw [point_cast m a,point_cast m b,point_cast m c]
    simp [orient,k,det]
  rw [id]
  exact_mod_cast gap

theorem pair {m : ℕ} (hm : 0<m) (a b : Anchor m) (ab : a≠b) :
    1 ≤ sqDist (pos m a) (pos m b) := by
  classical
  have enough : 2 < Fintype.card (Anchor m) := by simp [Anchor,Fintype.card_sum]
  have less : ({a,b}:Finset (Anchor m)).card < (Finset.univ : Finset (Anchor m)).card :=
    (Finset.card_le_two (a:=a) (b:=b)).trans_lt (by rw [Finset.card_univ]; exact enough)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  have distinct : pointZ m a ≠ pointZ m b := by
    intro same
    apply nonzero hm a b c ab (Ne.symm hc.1) (Ne.symm hc.2)
    simp [same,det]
  let x := (pointZ m b).1-(pointZ m a).1
  let y := (pointZ m b).2-(pointZ m a).2
  have distance_pos : 0 < x^2+y^2 := by
    by_cases z : x=0
    · have nz : y≠0 := by
        intro h
        exact distinct (Prod.ext (sub_eq_zero.mp z).symm (sub_eq_zero.mp h).symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero nz)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero z) (sq_nonneg _)
  have whole : (1:ℤ) ≤ x^2+y^2 := by omega
  have id : sqDist (pos m a) (pos m b) = ((x^2+y^2:ℤ):ℝ) := by
    rw [point_cast m a,point_cast m b]
    simp [sqDist,x,y]
  rw [id]
  exact_mod_cast whole

end MostLikelyDelaunay.HullAnchorMargins
