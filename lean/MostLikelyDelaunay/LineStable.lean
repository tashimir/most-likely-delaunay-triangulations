-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineMachine
import MostLikelyDelaunay.LineRandomVariables

namespace MostLikelyDelaunay.LineStable
open LineSorting LineSortingBits SortedGaussianPath LineMachine

variable {n : ℕ}

def Before (d : Fin n → ℚ) (i j : Fin n) : Prop := d i<d j ∨ (d i=d j ∧ i<j)

instance (d : Fin n → ℚ) : Std.Antisymm (Before d) where
  antisymm a b h k := by
    exfalso
    rcases h with h | ⟨h₁,h₂⟩ <;> rcases k with k | ⟨k₁,k₂⟩
    · exact lt_asymm h k
    · rw [k₁] at h; exact lt_irrefl _ h
    · rw [h₁] at k; exact lt_irrefl _ k
    · exact lt_asymm h₂ k₂

private theorem insert_before (d : Fin n → ℚ) (x : Fin n) (s : List (Fin n))
    (hs : s.Pairwise (Before d)) (hx : ∀ y∈s, x<y) :
    (PlaneLayoutOrder.insert (fun i j=>decide (d i≤d j)) x s).Pairwise (Before d) := by
  induction s with
  | nil => simp [PlaneLayoutOrder.insert]
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    simp only [PlaneLayoutOrder.insert]
    split <;> rename_i h
    · have le : d x≤d y := by simpa using h
      refine List.pairwise_cons.mpr ⟨fun z hz=>?_,hs⟩
      have lez : d x≤d z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le
        · rcases head z hz with b | ⟨b,_⟩
          · exact le.trans b.le
          · exact le.trans b.le
      rcases lez.lt_or_eq with lt | eq
      · exact .inl lt
      · exact .inr ⟨eq,hx z hz⟩
    · have lt : d y<d x := by simpa using h
      refine List.pairwise_cons.mpr ⟨fun z hz=>?_,ih tail (fun z hz=>hx z (.tail _ hz))⟩
      rcases List.mem_cons.mp ((PlaneLayoutOrder.insert_perm _ x ys).mem_iff.mp hz) with rfl | hz
      · exact .inl lt
      · exact head z hz

private theorem columns_before (d : Fin n → ℚ) (xs : List (Fin n)) (hxs : xs.Pairwise (·<·)) :
    (PlaneLayoutOrder.columns (fun i j=>decide (d i≤d j)) xs).Pairwise (Before d) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp hxs
    exact insert_before d x _ (ih rest)
      (fun y hy=>low y ((PlaneLayoutOrder.columns_perm _ xs).mem_iff.mp hy))

theorem insertion_before (d : Fin n → ℚ) : (insertionLabels d).Pairwise (Before d) :=
  columns_before d _ (List.pairwise_lt_finRange n)

def Lex (x y : Record) : Prop := x.1<y.1 ∨ (x.1=y.1 ∧ x.2<y.2)

private theorem lex_of {x y : Record} (le : x.1≤y.1) (lab : x.2<y.2) : Lex x y := by
  rcases le.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h,lab⟩

private theorem mean_le {x y : Record} (h : Lex x y) : x.1≤y.1 := by
  rcases h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

private theorem merge_lex (a b : List Record) (ha : a.Pairwise Lex) (hb : b.Pairwise Lex)
    (cross : ∀ x∈a, ∀ y∈b, x.2<y.2) :
    (List.merge a b (fun x y=>decide (x.1≤y.1))).Pairwise Lex := by
  induction a generalizing b with
  | nil => simpa using hb
  | cons x a ih =>
    induction b with
    | nil => simpa using ha
    | cons y b jb =>
      obtain ⟨hx,ha'⟩ := List.pairwise_cons.mp ha
      obtain ⟨hy,hb'⟩ := List.pairwise_cons.mp hb
      rw [List.cons_merge_cons]
      split <;> rename_i h
      · have le : x.1≤y.1 := by simpa using h
        refine List.pairwise_cons.mpr ⟨fun z hz=>?_,
          ih (y::b) ha' hb (fun u hu v hv=>cross u (.tail _ hu) v hv)⟩
        rcases List.mem_merge.mp hz with hz | hz
        · exact hx z hz
        · apply lex_of _ (cross x (.head _) z hz)
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le
          · exact le.trans (mean_le (hy z hz))
      · have lt : y.1<x.1 := by simpa using h
        refine List.pairwise_cons.mpr ⟨fun z hz=>?_,
          jb hb' (fun u hu v hv=>cross u hu v (.tail _ hv))⟩
        rcases List.mem_merge.mp hz with hz | hz
        · left
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt
          · exact lt.trans_le (mean_le (hx z hz))
        · exact hy z hz

private theorem sort_lex (k : ℕ) (xs : List Record) (lab : xs.Pairwise (fun x y=>x.2<y.2))
    (room : xs.length≤2^k) :
    (sort (fun x y : Record=>decide (x.1≤y.1)) k xs).1.Pairwise Lex := by
  induction k generalizing xs with
  | zero =>
    change xs.Pairwise Lex
    rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact .nil
    · exact List.pairwise_singleton _ _
    · simp at room
  | succ k ih =>
    dsimp only [sort]
    rw [(merge_spec ..).1]
    have parts := xs.take_append_drop (2^k)
    rw [←parts,List.pairwise_append] at lab
    obtain ⟨lt,ld,cross⟩ := lab
    apply merge_lex
    · exact ih _ lt (by simp)
    · exact ih _ ld (by simp only [List.length_drop]; rw [pow_succ] at room; omega)
    · intro x hx y hy
      exact cross x ((perm ..).mem_iff.mp hx) y ((perm ..).mem_iff.mp hy)

theorem solve_lex (xs : List Record) (lab : xs.Pairwise (fun x y=>x.2<y.2)) :
    (solve xs).1.Pairwise Lex := by
  have e : LineSortingBits.compare=fun x y : Record=>decide (x.1≤y.1) :=
    funext fun x=>funext fun y=>compare_eq x y
  change (sort LineSortingBits.compare (xs.length.log2+1) xs).1.Pairwise Lex
  rw [e]
  exact sort_lex _ xs lab Nat.lt_log2_self.le

private theorem record_label [NeZero n] (d : Fin n → ℚ) {r : Record} (h : r∈ordered d) :
    ∃ i : Fin n, r=(d i,i.val) ∧ label (n:=n) r=i := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((solves (records d)).1.mem_iff.mp h)
  refine ⟨i,rfl,Fin.ext ?_⟩
  simp [label]

theorem labels_before [NeZero n] (d : Fin n → ℚ) : (labels d).Pairwise (Before d) := by
  have lab : (records d).Pairwise (fun x y=>x.2<y.2) :=
    List.pairwise_ofFn.mpr (fun i j h=>h)
  rw [labels,List.pairwise_map]
  apply (solve_lex _ lab).imp_of_mem
  intro x y hx hy h
  obtain ⟨i,rfl,hi⟩ := record_label d hx
  obtain ⟨j,rfl,hj⟩ := record_label d hy
  rw [hi,hj]
  rcases h with h | ⟨h₁,h₂⟩
  · exact .inl h
  · exact .inr ⟨h₁,h₂⟩

theorem insertion_eq_labels [NeZero n] (d : Fin n → ℚ) : insertionLabels d=labels d :=
  List.Perm.eq_of_pairwise' (insertion_before d) (labels_before d)
    ((PlaneLayoutOrder.columns_perm _ _).trans (permutation_list d).symm)

private theorem label_values [NeZero n] (d : Fin n → ℚ) :
    (labels d).map Fin.val=(ordered d).map Prod.snd := by
  rw [labels,List.map_map]
  apply List.map_congr_left
  intro r hr
  obtain ⟨i,rfl,hi⟩ := record_label d hr
  exact congrArg Fin.val hi

private theorem zip_snd (xs : List Record) :
    (xs.map Prod.snd).zip (xs.map Prod.snd).tail=List.zipWith (fun a b=>(a.2,b.2)) xs xs.tail := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem order_eq [NeZero n] (d : Fin n → ℚ) :
    order.val (List.ofFn d)=List.ofFn (fun i=>(permutation d i).val) := by
  rw [order_val,insertion_eq_labels]
  have len : (labels d).length=n := by simpa using (permutation_list d).length_eq
  apply List.ext_getElem
  · simp [len]
  · intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_ofFn]
    rfl

theorem path_eq [NeZero n] (d : Fin n → ℚ) :
    path.val (List.ofFn d)=LineRandomVariables.edgeRows (permutation d) := by
  rw [path_val,insertion_eq_labels,label_values,zip_snd,←links_value]
  exact LineRandomVariables.written_edges d

end MostLikelyDelaunay.LineStable
