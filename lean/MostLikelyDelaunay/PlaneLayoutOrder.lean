-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.OrthogonalSweepDrawing

namespace MostLikelyDelaunay.PlaneLayoutOrder

def insert (before : E → E → Bool) (x : E) : List E → List E
  | [] => [x]
  | y::ys => if before x y then x::y::ys else y::insert before x ys

def columns (before : E → E → Bool) : List E → List E
  | [] => []
  | x::xs => insert before x (columns before xs)

theorem insert_perm (b : E → E → Bool) (x : E) (xs : List E) :
    (insert b x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih =>
    simp only [insert]; split
    · exact .refl _
    · exact (ih.cons a).trans (List.Perm.swap x a as)

theorem columns_perm (b : E → E → Bool) (xs : List E) : (columns b xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih => exact (insert_perm b a _).trans (ih.cons a)

def Eliminates (top : E → ℕ) (b : E → E → Bool) :=
  ∀ x a c, top x ≤ top a → top x ≤ top c → b a x = true → b x c = true → b a c = true

private theorem insert_good (top : E → ℕ) (b : E → E → Bool) (elim : Eliminates top b)
    (asym : ∀ a c, b a c = true → b c a = false) (x : E) (xs : List E)
    (low : ∀ y∈xs, top x ≤ top y) (good : xs.Pairwise fun a c => b c a=false) :
    (insert b x xs).Pairwise fun a c => b c a=false := by
  induction xs with
  | nil => simp [insert]
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp good
    simp only [insert]
    split <;> rename_i h
    · apply List.pairwise_cons.mpr
      refine ⟨?_,good⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact asym _ _ h
      · cases q : b c x with
        | false => rfl
        | true =>
          have bad := elim x c a (low _ (.tail _ hc)) (low _ (.head _)) q h
          simp [head c hc] at bad
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun y hy => low y (.tail _ hy)) tail⟩
      intro c hc
      rcases List.mem_cons.mp ((insert_perm b x as).mem_iff.mp hc) with rfl|hc
      · simpa using h
      · exact head _ hc

theorem columns_sorted (top : E → ℕ) (b : E → E → Bool) (elim : Eliminates top b)
    (asym : ∀ a c, b a c=true → b c a=false) (xs : List E)
    (order : xs.Pairwise fun a c => top a ≤ top c) :
    (columns b xs).Pairwise fun a c => b c a=false := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp order
    exact insert_good top b elim asym x _ (fun y hy => low y ((columns_perm b xs).mem_iff.mp hy)) (ih rest)

def byTop (top : E → ℕ) (xs : List E) := columns (fun a c => decide (top a≤top c)) xs

private theorem height_insert (top : E → ℕ) (x : E) (xs : List E)
    (ok : xs.Pairwise fun a c => top a≤top c) :
    (insert (fun a c => decide (top a≤top c)) x xs).Pairwise fun a c => top a≤top c := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp ok
    simp only [insert]; split <;> rename_i h
    · have le : top x≤top y := by simpa using h
      refine List.pairwise_cons.mpr ⟨?_,ok⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact le
      · exact le.trans (hy _ hz)
    · refine List.pairwise_cons.mpr ⟨?_,ih hys⟩
      intro z hz; rcases List.mem_cons.mp ((insert_perm _ _ _).mem_iff.mp hz) with rfl|hz
      · simp at h; omega
      · exact hy _ hz

theorem height_sorted (top : E → ℕ) (xs : List E) :
    (byTop top xs).Pairwise fun a c => top a ≤ top c := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact height_insert top x _ ih
def layout (top : E → ℕ) (b : E → E → Bool) (xs : List E) := columns b (byTop top xs)

theorem layout_perm (top : E → ℕ) (b : E → E → Bool) (xs : List E) :
    (layout top b xs).Perm xs := (columns_perm b _).trans (columns_perm _ _)

theorem layout_sorted (top : E → ℕ) (b : E → E → Bool) (elim : Eliminates top b)
    (asym : ∀ a c, b a c=true → b c a=false) (xs : List E) :
    (layout top b xs).Pairwise fun a c => b c a=false := by
  apply columns_sorted top b elim asym
  exact height_sorted top xs

private theorem index_sorted [DecidableEq E] (b : E → E → Bool) (xs : List E)
    (sorted : xs.Pairwise fun a c => b c a=false) {a c : E}
    (ha : a∈xs) (hc : c∈xs) (less : b a c=true) (ne : a≠c) : xs.idxOf a < xs.idxOf c := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp sorted
    by_cases eq : a=x
    · subst x; simp [ne]
    · have ha' : a∈xs := List.mem_of_ne_of_mem eq ha
      by_cases eqc : c=x
      · subst x; simp [h a ha'] at less
      · have hc' : c∈xs := List.mem_of_ne_of_mem eqc hc
        simpa [List.idxOf_cons,eq,Ne.symm eq,eqc,Ne.symm eqc] using ih t ha' hc'

theorem rank_lt [DecidableEq E] (top : E → ℕ) (b : E → E → Bool) (elim : Eliminates top b)
    (asym : ∀ a c, b a c=true → b c a=false) (xs : List E)
    {a c : E} (ha : a∈xs) (hc : c∈xs) (h : b a c=true) :
    (layout top b xs).idxOf a < (layout top b xs).idxOf c := by
  exact index_sorted b _ (layout_sorted top b elim asym xs)
    ((layout_perm top b xs).mem_iff.mpr ha) ((layout_perm top b xs).mem_iff.mpr hc) h
    (fun e => by subst c; simpa [h] using asym a a h)

end MostLikelyDelaunay.PlaneLayoutOrder
