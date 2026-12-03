-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VisibilityOutline
import MostLikelyDelaunay.RouteSimple

namespace MostLikelyDelaunay.OutlineValidity

open BarOutline RouteSimple OrthogonalVisibility VisibilityOutline

def side {n m : ℕ} (D : Bars n m) (v : Fin n) (up : Bool) :=
  let endpoint := if up then D.low else D.high
  ((ends endpoint v).map (armOf D)).mergeSort (fun a b => decide (coord up a.1 ≤ coord up b.1))

theorem belongs {n m : ℕ} {D : Bars n m} {v : Fin n} {up : Bool} {a : Arm} :
    a∈side D v up ↔ ∃ e, (if up then D.low e else D.high e)=v ∧ armOf D e=a := by
  simp only [side,List.mem_mergeSort,List.mem_map,ends,List.mem_filter,List.mem_finRange,true_and,
    decide_eq_true_eq]; cases up <;> rfl

private theorem ordered {n m : ℕ} (D : Bars n m) (v : Fin n) (up : Bool) :
    (side D v up).Pairwise (fun a b => coord up a.1 + 100 ≤ coord up b.1) := by
  let f (a : Arm) := coord up a.1
  let cmp (a b : Arm) := decide (f a ≤ f b)
  have sorted : (side D v up).Pairwise (fun a b => f a ≤ f b) := by
    have s := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c; simp only [cmp,decide_eq_true_eq]; exact le_trans)
      (by intro a b; simpa [cmp] using le_total (f a) (f b))
      ((ends (if up then D.low else D.high) v).map (armOf D))
    simpa only [cmp,decide_eq_true_eq,side] using s
  have inject : Function.Injective (armOf D) := by
    intro e g h; by_contra ne
    have hg := column_gap D ne
    have eq := congrArg Prod.fst h
    change (column D e : ℤ) = (column D g : ℤ) at eq; omega
  have unique : (side D v up).Nodup := by
    unfold side; exact (List.mergeSort_perm ..).nodup_iff.mpr
      ((List.nodup_finRange _).filter _ |>.map inject)
  apply (sorted.and unique).imp_of_mem
  intro a b ha hb hab
  obtain ⟨e,_,rfl⟩ := belongs.mp ha
  obtain ⟨g,_,rfl⟩ := belongs.mp hb
  have ne : e ≠ g := fun eq => hab.2 (congrArg _ eq)
  have gap := column_gap D ne
  obtain ⟨less,_⟩ := hab
  cases up <;> simp only [f,coord,armOf,Bool.false_eq_true,↓reduceIte] at less ⊢ <;> omega

private theorem good_list {up : Bool} {h s t : ℤ} {xs : List Arm}
    (span : coord up s < coord up t)
    (first : ∀ a∈xs, coord up s < coord up a.1)
    (last : ∀ a∈xs, coord up a.1+20 < coord up t)
    (tip : ∀ a∈xs, coord up (outer up a) < coord up (base up h))
    (order : xs.Pairwise (fun a b => coord up a.1+100 ≤ coord up b.1)) : Good up h s t xs := by
  induction xs generalizing s with
  | nil => exact span
  | cons a as ih =>
    have ha : a∈a::as := by simp
    have exitEq : coord up (exitX up a) = coord up a.1+20 := by cases up <;> simp [coord,exitX]; omega
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp order
    refine ⟨first _ ha,tip _ ha,ih ?_ ?_ (fun b hb => last _ (.tail _ hb))
      (fun b hb => tip _ (.tail _ hb)) rest⟩
    · rw [exitEq]; exact last _ ha
    · intro b hb; have := head _ hb; omega

def firstX {n m : ℕ} (D : Bars n m) (v : Fin n) (up : Bool) : ℤ :=
  if up then (right D v:ℤ)+10 else (left D v:ℤ)-10
def lastX {n m : ℕ} (D : Bars n m) (v : Fin n) (up : Bool) : ℤ :=
  if up then (left D v:ℤ)-10 else (right D v:ℤ)+10

theorem good_side {n m : ℕ} (D : Bars n m) (ok : Clear D) (v : Fin n) (up : Bool) :
    Good up (level D v) (firstX D v up) (lastX D v up) (side D v up) := by
  have ordered_lr : left D v≤right D v := by
    have := Nat.mul_le_mul_left (m+2) (rank_monotone (ok.order v) (xs D))
    unfold left right xbase; omega
  have within (a) (ha : a∈side D v up) :
      (left D v:ℤ)+100 ≤ a.1 ∧ a.1+100 ≤ (right D v:ℤ) := by
    obtain ⟨e,eq,rfl⟩ := belongs.mp ha
    apply endpoints D ok e v; cases up <;> simp_all
  apply good_list
  · cases up <;> simp only [coord,firstX,lastX,Bool.false_eq_true,↓reduceIte] <;> omega
  · intro a ha; have := within a ha
    cases up <;> simp only [coord,firstX,Bool.false_eq_true,↓reduceIte] <;> omega
  · intro a ha; have := within a ha
    cases up <;> simp only [coord,lastX,Bool.false_eq_true,↓reduceIte] <;> omega
  · intro a ha; obtain ⟨e,eq,rfl⟩ := belongs.mp ha
    have span := level_before D (ok.upwards e)
    cases up <;> simp only [Bool.false_eq_true,↓reduceIte] at eq <;> subst v <;>
      simp only [coord,base,outer,armOf,RouteGeometry.mid,corridor,Bool.false_eq_true,↓reduceIte] <;> omega
  · exact ordered D v up

theorem actual_sides {n m : ℕ} (D : Bars n m) (ok : Clear D) (v : Fin n) :
    let b := outline D v
    Good false b.level (b.left-10) (b.right+10) b.down ∧
      Good true b.level (b.right+10) (b.left-10) b.up := by
  constructor
  · exact good_side D ok v false
  · have h := good_side D ok v true
    simpa only [firstX,lastX,side,coord,↓reduceIte,neg_le_neg_iff,outline] using h

end MostLikelyDelaunay.OutlineValidity
