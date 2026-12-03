-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCostLists
import MostLikelyDelaunay.FaceCostRational
import MostLikelyDelaunay.GuardedCompletion

namespace MostLikelyDelaunay.GuardCost

open GridCurves GuardTriangle FaceCost FaceCost.Code

def maximum : List ℚ → ℚ
  | [] => 0
  | x::xs => max x (maximum xs)

private theorem maximum_zero_or_mem (xs : List ℚ) : maximum xs=0 ∨ maximum xs∈xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases max_choice x (maximum xs) with h | h
    · exact Or.inr (by simp [maximum,h])
    · simpa only [maximum,h,List.mem_cons] using ih.imp_right (fun p => Or.inr p)

private theorem maximum_width (xs : List ℚ) : width (maximum xs) ≤ width xs+width (0:ℚ) := by
  rcases maximum_zero_or_mem xs with h|h
  · rw [h]; omega
  · have := width_le_of_mem h; omega

def maxOp : Code (ℚ × ℚ) ℚ := ifC (leQ fstC sndC) sndC fstC

theorem maxOp_val (x y : ℚ) : maxOp.val (x,y)=max x y := by
  change (if decide (x≤y)=true then y else x)=_
  by_cases h : x≤y
  · simp [h]
  · simp [h,max_eq_left (le_of_not_ge h)]

private def maxScanCost : List ℚ → ℕ
  | [] => width (0:ℚ)+1
  | x::xs => maxScanCost xs + maxOp.cost (x,maximum xs)+width (x,maximum xs)+2

private def cmpWidth (n : ℕ) := 2*n+width (0:ℚ)+1
private def cmpWidthP : P := .plus (.times (.k 2) .var) (.k (width (0:ℚ)+1))
private theorem cmp_eval (n : ℕ) : cmpWidthP.atN n = cmpWidth n := by
  change 2*n+(width (0:ℚ)+1)=2*n+width (0:ℚ)+1
  omega

private theorem scan_bound (N : ℕ) (xs : List ℚ) (h : width xs≤N) :
    maxScanCost xs ≤ (xs.length+1)*(maxOp.cap.atN (cmpWidth N)+cmpWidth N+width (0:ℚ)+3) := by
  induction xs with
  | nil =>
    change width (0:ℚ)+1 ≤ 1*_
    rw [one_mul]; omega
  | cons x xs ih =>
    change width x+1+width xs≤N at h
    have tail := ih (by omega)
    have hw := maximum_width xs
    have small : width (x,maximum xs) ≤ cmpWidth N := by
      change width x+width (maximum xs)+1 ≤ 2*N+width (0:ℚ)+1; omega
    have bound := (maxOp.valid (x,maximum xs)).trans (maxOp.cap.monotone small)
    change maxScanCost xs+maxOp.cost (x,maximum xs)+width (x,maximum xs)+2 ≤
      (xs.length+1+1)*_
    rw [Nat.succ_mul]; omega

def maximumC : Code (List ℚ) ℚ where
  val := maximum
  cost := maxScanCost
  cap := .plus (.plus .var (.k (width (0:ℚ))))
    (.times (.plus .var (.k 1)) (.plus (.plus (.comp maxOp.cap cmpWidthP) cmpWidthP) (.k (width (0:ℚ)+3))))
  valid xs := by
    have a := maximum_width xs
    have c := scan_bound (width xs) xs le_rfl
    have d := length_le_width xs
    change _ ≤ width xs+width (0:ℚ)+(width xs+1)*
      (maxOp.cap.atN (cmpWidthP.atN _)+cmpWidthP.atN _+(width (0:ℚ)+3))
    simp only [cmp_eval]
    rw [Nat.add_assoc (maxOp.cap.atN _ + _) (width (0:ℚ)) 3] at c
    exact Nat.add_le_add a (c.trans (Nat.mul_le_mul_right _ (by omega)))

def mag (p : Point) : ℚ := max |p.1| |p.2|

private theorem maximum_le (xs : List ℚ) (r : ℚ) (hz : 0≤r) (hs : ∀ x∈xs, x≤r) : maximum xs≤r := by
  induction xs with
  | nil => exact hz
  | cons a xs ih => exact max_le (hs _ (by simp)) (ih (fun x hx => hs _ (by simp [hx])))

private theorem le_maximum (xs : List ℚ) : 0≤maximum xs ∧ ∀ x∈xs,x≤maximum xs := by
  induction xs with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons a xs ih =>
    refine ⟨ih.1.trans (le_max_right ..),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left ..
    · exact (ih.2 _ h).trans (le_max_right ..)

def half (ps : List Point) := maximum (ps.map mag)+1

theorem half_val (ps : List Point) : half ps = GuardTriangle.halfWidth ps.toFinset := by
  let S := insert ((0,0):Point) ps.toFinset
  have ne : S.Nonempty := Finset.insert_nonempty ..
  change maximum (ps.map mag)+1=S.sup' ne mag+1
  congr 1
  apply le_antisymm
  · apply maximum_le
    · have z := Finset.le_sup' (s:=S) mag (Finset.mem_insert_self (0,0) ps.toFinset)
      have z0 : mag ((0,0):Point)=0 := by norm_num [mag]
      rw [z0] at z
      exact z
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact Finset.le_sup' (s:=S) mag (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp))
  · apply Finset.sup'_le
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hm
    · simpa [mag] using (le_maximum (ps.map mag)).1
    · exact (le_maximum _).2 _ (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hm,rfl⟩)

def halfC : Code (List Point × List Point) ℚ :=
  let mags : Code (List Point × List Point) (List ℚ) :=
    mapWith appendC (compose maxOp (pair (absQ (left sndC)) (absQ (right sndC))))
  add (compose maximumC mags) (constC 1)

theorem halfC_val (ps cs : List Point) :
    halfC.val (ps,cs)=GuardTriangle.halfWidth (ps.toFinset ∪ cs.toFinset) := by
  have eq : ((ps++cs).map (fun p => maxOp.val (|p.1|,|p.2|)))=(ps++cs).map mag :=
    List.map_congr_left (fun p _ => maxOp_val ..)
  change maximum ((ps++cs).map (fun p => maxOp.val (|p.1|,|p.2|)))+1=_
  rw [eq]
  simpa [half] using half_val (ps++cs)

private def midpoint (H : ℚ) (c : Corner) : Point :=
  (((lower H c).1+(upper H c).1)/2,((lower H c).2+(upper H c).2)/2)

private def offsets (c : Corner) : ℚ × ℚ :=
  match c with | .left => (-11/2,-7/2) | .right => (11/2,-7/2) | .top => (0,13/2)

def midC (c : Corner) : Code ℚ Point :=
  let s := add idC (constC 1)
  pair (mul (constC (offsets c).1) s) (mul (constC (offsets c).2) s)

theorem midC_val (c : Corner) (H : ℚ) : (midC c).val H=midpoint H c := by
  change ((offsets c).1*(H+1),(offsets c).2*(H+1))=_
  cases c <;> apply Prod.ext <;> simp [midpoint,offsets,lower,upper] <;> ring

def step (sel : Code (List Point × Point × ℚ) Point) (c : Corner) :
    Code (List Point × ℚ) (List Point × ℚ) :=
  let rad := divQ (add sndC (constC 1)) (constC 4)
  let next := compose sel (pair fstC (pair (compose (midC c) sndC) rad))
  pair (compose appendC (pair fstC (singletonC next))) sndC

theorem step_val (sel : Code (List Point × Point × ℚ) Point)
    (spec : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r)
    (c : Corner) (ps : List Point) (H : ℚ) :
    (step sel c).val (ps,H)=(ps++[GuardInsertion.pick ps.toFinset H c],H) := by
  change (ps++[sel.val (ps,(midC c).val H,(H+1)/4)],H)=_
  rw [spec,midC_val]
  rfl

def guarded (sel : Code (List Point × Point × ℚ) Point) :
    Code (List Point × List Point) (List Point) :=
  let start := pair fstC halfC
  left (compose (step sel .top) (compose (step sel .right) (compose (step sel .left) start)))

theorem guarded_val (sel : Code (List Point × Point × ℚ) Point)
    (spec : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r)
    (ps cs : List Point) : (guarded sel).val (ps,cs)=GuardedCompletion.guarded ps cs := by
  let H := GuardTriangle.halfWidth (ps.toFinset ∪ cs.toFinset)
  change ((step sel .top).val ((step sel .right).val ((step sel .left).val (ps,halfC.val (ps,cs))))).1=_
  rw [halfC_val,step_val _ spec .left,step_val _ spec .right,step_val _ spec .top]
  simp [GuardedCompletion.guarded,GuardedCompletion.guards,GuardInsertion.build,List.append_assoc,
    Finset.insert_comm]

end MostLikelyDelaunay.GuardCost
