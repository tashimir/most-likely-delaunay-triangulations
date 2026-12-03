-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutTables

namespace MostLikelyDelaunay.PlaneLayoutCompletion

open RoutingInput FaceCost BitArithmeticWords GridCurves PlaneLayoutSegments PlaneLayoutDrawing
open DrawingToCells ContactLayoutFromDrawing

def run (n m : ℕ) (table : PlaneLayoutTables.Input) (ends : List (ℕ×ℕ)) (t u : ℚ) :
    Meter (List Point × List Point) :=
  let layout := PlaneLayoutTables.program
  let c := fromTables n m (layout.val table,ends) t u
  ⟨c.val,layout.cost table+c.cost⟩

def size (P : Drawing n m) (t u : ℚ) :=
  width (PlaneLayoutTables.input P)+width (List.ofFn (fun e => (((P.lo e).val:ℚ),((P.hi e).val:ℚ))))+
    width t+width u+n+m+2

theorem polynomial : ∃ C k : ℕ, ∀ {n m} (P : Drawing n m),
    Function.Injective P.row → Noncrossing (tracks P) → Cubic (edges P) →
    ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    let r := run n m (PlaneLayoutTables.input P) (endpoints (bars P)) t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 ∧
      r.cost+CompletionTheorem.bitTime r.val.1 r.val.2 ≤ C*(size P t u+1)^k := by
  obtain ⟨a,i,geometry⟩ := from_drawing
  let code := PlaneLayoutTables.program
  let span : P := .plus code.cap .var
  let cap : P := .plus code.cap (.times (.k a) (powP span i))
  obtain ⟨c,k,est⟩ := cap.power
  refine ⟨c,k,fun {n m} P rows ok cubic {t u} ht hu => ?_⟩
  have same : OrthogonalVisibility.Clear (bars P) := clear P rows ok (has_incident P cubic)
  have rep : Represents (bars P) (edges P) := fun _ => .inl ⟨rfl,rfl⟩
  obtain ⟨input,done,count,runtime⟩ := geometry (edges P) (bars P) rep cubic same ht hu
  let x := PlaneLayoutTables.input P
  let N := size P t u
  have compiled : code.val x=OrthogonalCost.data (bars P) := PlaneLayoutTables.table_exact P rows cubic
  have widthInput : width x≤N := by dsimp [N,x,size]; omega
  have budget := (code.valid x).trans (code.cap.monotone widthInput)
  have preCost : code.cost x≤code.cap.atN N := (Nat.le_add_left ..).trans budget
  rw [compiled] at budget
  have enc : encodingSize (bars P) t u+1≤span.atN N := by
    change width (OrthogonalCost.data (bars P)) + width (List.ofFn (fun e => (((P.lo e).val:ℚ),((P.hi e).val:ℚ))))+width t+width u+n+m+1+1 ≤ code.cap.atN N+N
    dsimp only [N,size] at budget ⊢; omega
  have total := runtime.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left enc i))
  dsimp only
  change PlaneLayoutTables.program.val x=_ at compiled
  dsimp only [run]; rw [compiled]
  refine ⟨input,done,count,?_⟩
  change code.cost x+(runDrawing (bars P) t u).cost+CompletionTheorem.bitTime _ _ ≤ _
  rw [Nat.add_assoc]
  apply (Nat.add_le_add preCost total).trans
  simpa only [cap,FaceCost.P.atN,powP_at,N] using est N

end MostLikelyDelaunay.PlaneLayoutCompletion
