-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputPacking

namespace MostLikelyDelaunay.BitGridInputProgram

open BitGridInputPacking FaceCost FaceCost.Code

abbrev Row := ℚ × PlaneLayoutGridTables.Entry
abbrev Input := List Row × List PlaneLayoutGridTables.Entry

def row (P : Pieces n m) (v : Fin n) : Row := (P.group v,v.val,P.x v,P.y v)

def input (P : Pieces n m) : Input :=
  (List.ofFn (row P), List.ofFn (PlaneLayoutGridTables.edge (drawing P)))

def groups : Code (List Row) (List ℚ) := mapWith idC (left sndC)

def shiftRow : Code (List Row × Row) PlaneLayoutGridTables.Entry :=
  let atRow := right sndC
  let rank := compose OrthogonalCost.rankC (pair (left sndC) (compose groups fstC))
  pair (left atRow) (pair (add (mul (constC 2) rank) (left (right atRow))) (right (right atRow)))

def program : Code Input PlaneLayoutGridTables.Input :=
  pair (compose (mapWith idC shiftRow) fstC) sndC

private theorem rank_keys (xs : List ℕ) (c : ℕ) :
    OrthogonalVisibility.rank c (xs.map (fun a : ℕ => (a:ℚ))) = prior xs c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x<c
    · have hh : (x:ℚ)<c := by exact_mod_cast h
      simp [OrthogonalVisibility.rank,prior,h,hh] at ih ⊢; omega
    · have hh : ¬ (x:ℚ)<c := by exact_mod_cast h
      simpa [OrthogonalVisibility.rank,prior,h,hh] using ih

theorem exact_output (P : Pieces n m) :
    program.val (input P) = PlaneLayoutGridTables.input (drawing P) := by
  refine Prod.ext ?_ rfl
  change (List.ofFn (row P)).map (fun r => shiftRow.val (List.ofFn (row P),r)) =
    List.ofFn (PlaneLayoutGridTables.vertex (drawing P))
  rw [List.map_ofFn]; apply congrArg List.ofFn; funext i
  have gr : groups.val (List.ofFn (row P))=(List.ofFn P.group).map (fun j : ℕ => (j:ℚ)) := by
    change (List.ofFn (row P)).map Prod.fst = _
    simp only [List.map_ofFn]; rfl
  have h := OrthogonalCost.rank_value (P.group i) (groups.val (List.ofFn (row P)))
  rw [gr,rank_keys] at h
  change ((i.val:ℚ),2*OrthogonalCost.rankC.val ((P.group i:ℚ),groups.val (List.ofFn (row P)))+P.x i,(P.y i:ℚ)) =
    ((i.val:ℚ),(horizontal P i:ℚ),(P.y i:ℚ))
  rw [gr,h]; simp [horizontal,offset]

theorem translate_polynomial :
    ∃ C k : ℕ, ∀ (z : Input), width (program.val z)+program.cost z ≤ C*(width z+1)^k := by
  obtain ⟨c,k,h⟩ := program.cap.power
  exact ⟨c,k,fun z => (program.valid z).trans (h (width z))⟩

theorem completion_polynomial :
    ∃ C k : ℕ, ∀ {n m} (P : Pieces n m), RoutingInput.Cubic P.g →
    ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      let z := input P
      let r := PlaneLayoutFromGrid.run n m (program.val z) t u
      DrawingToCells.CompletionInput r.val.1 r.val.2 ∧
      CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 ∧
      program.cost z+r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤
        C*(width z+width t+width u+6)^k := by
  obtain ⟨a,j,call⟩ := PlaneLayoutFromGrid.construct
  let total : FaceCost.P := .plus program.cap (.times (.k a) (FaceCost.powP (.plus program.cap .var) j))
  obtain ⟨c,k,bound⟩ := total.power
  refine ⟨c,k,fun {n m} P deg {t u} ht hu => ?_⟩
  dsimp only
  rw [exact_output]
  obtain ⟨ready,spec,counted,time⟩ := call (drawing P) (plane P) deg ht hu
  refine ⟨ready,spec,counted,?_⟩
  let z := input P
  let N := width z+width t+width u+5
  have zn : width z≤N := by dsimp [N]; omega
  have p := (program.valid z).trans (program.cap.monotone zn)
  have wk : width (PlaneLayoutGridTables.input (drawing P))≤program.cap.atN N := by
    rw [←exact_output P]
    dsimp only [z] at p
    omega
  have s : PlaneLayoutFromGrid.size (PlaneLayoutGridTables.input (drawing P)) t u+1≤program.cap.atN N+N := by
    have sz : width t+width u+5≤N := by dsimp [N]; omega
    unfold PlaneLayoutFromGrid.size; omega
  have rest := time.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left s j))
  have cost : program.cost z≤program.cap.atN N := by omega
  apply LE.le.trans _ (bound N)
  change _ ≤ program.cap.atN N + a*(FaceCost.powP (.plus program.cap .var) j).atN N
  rw [FaceCost.powP_at]
  rw [Nat.add_assoc]
  exact Nat.add_le_add cost rest

end MostLikelyDelaunay.BitGridInputProgram
