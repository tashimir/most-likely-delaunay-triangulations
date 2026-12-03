-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.GenericPosition
import MostLikelyDelaunay.RationalGridInsertion
import MostLikelyDelaunay.InsertionBox

namespace MostLikelyDelaunay.GenericPlacement

open InsertionBox RationalGridInsertion

def width (S : Finset Point) : ℕ := S.card^3+1

def select (S : Finset Point) (p : Point) (δ : ℚ) : Point :=
  ((candidates p δ (width S)).find? (fun x => decide (Fresh S x))).getD p

theorem select_spec (S : Finset Point) (p : Point) {δ : ℚ} (hd : 0<δ) :
    inside p (select S p δ) δ ∧ Fresh S (select S p δ) := by
  let k := width S
  let xs := candidates p δ k
  obtain ⟨w,hw,fresh⟩ := exists_geometric S (axis p.1 δ k) (axis p.2 δ k) S.card k
    le_rfl rfl (axis_card _ hd _) (axis_card _ hd _)
  have mem : w ∈ xs := (mem_candidates ..).2 hw
  cases eq : xs.find? (fun z => decide (Fresh S z)) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp eq w mem) (decide_eq_true fresh))
  | some z =>
    have hz := List.mem_of_find?_eq_some eq
    have found := List.find?_some (p := fun w => decide (Fresh S w)) eq
    have good : Fresh S z := of_decide_eq_true found
    have es : select S p δ = z := by change (xs.find? _).getD p = z; rw [eq]; rfl
    rw [es]
    exact ⟨(square_spec p hd k).2 z ((mem_candidates ..).1 hz),good⟩

def place (S : Finset Point) (δ : ℚ) : List Point → List Point
  | [] => []
  | p::ps =>
    let q := select S p δ
    q :: place (insert q S) δ ps

theorem displacements (S : Finset Point) {δ : ℚ} (hd : 0<δ) (ps : List Point) :
    List.Forall₂ (fun p x => inside p x δ) ps (place S δ ps) := by
  induction ps generalizing S with
  | nil => exact .nil
  | cons p ps ih => exact .cons (select_spec S p hd).1 (ih _)

theorem distinct (S : Finset Point) {δ : ℚ} (hd : 0<δ) (ps : List Point) :
    (place S δ ps).Nodup ∧ ∀ x ∈ place S δ ps, x ∉ S := by
  induction ps generalizing S with
  | nil => simp [place]
  | cons p ps ih =>
    let q := select S p δ
    obtain ⟨tail,apart⟩ := ih (insert q S)
    have fresh : q ∉ S := (select_spec S p hd).2.1
    constructor
    · exact List.nodup_cons.mpr ⟨fun h => apart q h (Finset.mem_insert_self ..),tail⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · exact fresh
      · exact fun h => apart x later (Finset.mem_insert_of_mem h)

theorem general_union (S : Finset Point) (old : GenericPosition.general S) {δ : ℚ}
    (hd : 0<δ) (ps : List Point) :
    GenericPosition.general (S ∪ (place S δ ps).toFinset) := by
  induction ps generalizing S with
  | nil => simpa [place] using old
  | cons p ps ih =>
    let q := select S p δ
    have fresh := (select_spec S p hd).2
    have next := ih (insert q S) (GenericPosition.insert old fresh.2.1 fresh.2.2)
    change GenericPosition.general (S ∪ (q :: place (insert q S) δ ps).toFinset)
    simpa only [List.toFinset_cons,Finset.insert_union,Finset.union_insert] using next

def trials (S : Finset Point) (δ : ℚ) : List Point → ℕ
  | [] => 0
  | p::ps => (candidates p δ (width S)).length + trials (insert (select S p δ) S) δ ps

theorem trial_bound (S : Finset Point) (δ : ℚ) (ps : List Point) (n : ℕ)
    (size : S.card + ps.length ≤ n) :
    trials S δ ps ≤ ps.length*(n^3+1)^2 := by
  induction ps generalizing S with
  | nil => simp [trials]
  | cons p ps ih =>
    have next := Finset.card_insert_le (select S p δ) S
    simp only [List.length_cons] at size ⊢
    have w : width S ≤ n^3+1 := by unfold width; gcongr; omega
    have cost := ih (insert (select S p δ) S) (by omega)
    rw [trials,candidate_count]
    calc
      _ ≤ (n^3+1)^2 + ps.length*(n^3+1)^2 := by
        exact Nat.add_le_add (by simpa [pow_two] using Nat.mul_le_mul w w) cost
      _ = _ := by ring

theorem perturb (ps : List Point) {δ : ℚ} (hd : 0<δ) :
    let xs := place ∅ δ ps
    List.Forall₂ (fun p x => inside p x δ) ps xs ∧ xs.Nodup ∧ GenericPosition.general xs.toFinset ∧
      trials ∅ δ ps ≤ ps.length*(ps.length^3+1)^2 := by
  exact ⟨displacements _ hd _,(distinct _ hd _).1,
    by simpa using general_union ∅ GenericPosition.empty hd ps,
    trial_bound _ _ _ _ (by simp)⟩

end MostLikelyDelaunay.GenericPlacement
