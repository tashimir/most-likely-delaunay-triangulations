-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridRealizerCompletion
import MostLikelyDelaunay.GridRealizerInput
import MostLikelyDelaunay.GridRealizerPipeline
import MostLikelyDelaunay.BitGridInputShelling

namespace MostLikelyDelaunay.GridInsertion.FromCanonical

open RoutingInput BitArithmeticWords FaceCost GridRealizer PlaneLayoutGrid
open Pipeline RankTape GridEncoding DrawingToCells

abbrev Endpoints := List (ℕ×ℕ)
def ends (g : Edges n m) : Endpoints := List.ofFn (fun e => ((g e).1.val,(g e).2.val))

def draw (n : ℕ) (a b : ℕ) (ss : List Instr) (es : Endpoints) : Meter PlaneLayoutGridTables.Input :=
  let ids := indices 0 n
  let xy := coords n ((a,b),ids.val) ss
  let vs := rows 0 xy.val
  let edges := rows 0 es
  ⟨(vs.val,edges.val),ids.cost+xy.cost+vs.cost+edges.cost⟩

def output {g : Edges n m} (tr : Transcript g) :=
  draw n tr.left.val tr.right.val (tr.steps.map instruction) (ends g)

def run (n m a b : ℕ) (ss : List Instr) (es : Endpoints) (t u : ℚ) :=
  let d := draw n a b ss es
  let final := PlaneLayoutFromGrid.run n m d.val t u
  (⟨final.val,d.cost+final.cost⟩ : Meter _)

theorem generated {g : Edges n m} (tr : Transcript g)
    (loops : ∀ e, (g e).1≠(g e).2)
    (simple : ∀ a b, a≠b → g a≠g b ∧ g a≠(g b).swap) :
    (output tr).val=PlaneLayoutGridTables.input (tr.ranks.drawing loops) := by
  have ids : (indices 0 n).val=labels n := by simp [index_value,labels]
  have xy := tr.coords_value loops simple
  dsimp only [header] at xy
  unfold output draw; dsimp only; rw [ids,xy,row_value]
  unfold ends; rw [row_value]
  simp only [Nat.zero_add,PlaneLayoutGridTables.input]
  rfl

def drawBudget : P := .plus (.plus (.k 2) (.times .var (.times (.k 12) (.plus .var (.k 4))))) <|
  .plus budget (.times (.k 20) (.plus (.times (.k 80) (powP (.plus .var (.k 1)) 2)) (.k 3)))

theorem generated_time {g : Edges n m} (tr : Transcript g)
    (loops : ∀ e, (g e).1≠(g e).2)
    (simple : ∀ a b, a≠b → g a≠g b ∧ g a≠(g b).swap) (hm : m≤3*n) :
    (output tr).cost≤ drawBudget.atN n := by
  let x := (indices 0 n)
  let z := coords n ((tr.left.val,tr.right.val),x.val) (tr.steps.map instruction)
  have ids : x.val=labels n := by simp [x,index_value,labels]
  have xy : z.cost≤budget.atN n := by
    dsimp [z]; rw [ids]; exact coords_time tr
  have small := inputWidth_of_edges (tr.ranks.drawing loops) hm (fun v => ⟨tr.ranks.coord_cap v 0,tr.ranks.coord_cap v 1⟩)
  rw [←generated tr loops simple] at small
  change width (rows 0 z.val).val + width (rows 0 (ends g)).val+1≤_ at small
  have V := row_cost 0 z.val; have E := row_cost 0 (ends g)
  have I := index_cost 0 n
  change x.cost+z.cost+(rows 0 z.val).cost+(rows 0 (ends g)).cost≤_
  change x.cost≤2+n*(12*(0+n+4)) at I
  simp only [Nat.zero_add] at I
  simp only [drawBudget,P.atN,powP_at]

  omega

set_option maxHeartbeats 1800000 in
theorem completion (t u : ℚ) (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    ∃ C k : ℕ, ∀ {n m} (g : Edges n m) (tr : Transcript g),
    (∀ e, (g e).1≠(g e).2) → (∀ a b, a≠b → g a≠g b ∧ g a≠(g b).swap) → Cubic g →
    let r := run n m tr.left.val tr.right.val (tr.steps.map instruction) (ends g) t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
    r.val.2.length≤96643*(n+1)^3 ∧ r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(n+1)^k := by
  obtain ⟨c,k,call⟩ := gridCompletion t u ht hu
  let P : FaceCost.P := .plus drawBudget (.times (.k c) (powP (.plus .var (.k 1)) k))
  obtain ⟨a,i,budgeted⟩ := P.power
  refine ⟨a,i,fun {n m} g tr loops simple cub => ?_⟩
  let D := tr.ranks.drawing loops
  have surf := tr.ranks.plane loops simple
  obtain ⟨ready,spec,count,time⟩ := call D surf cub (fun v => ⟨tr.ranks.coord_cap v _,tr.ranks.coord_cap v _⟩)
  have gen : (output tr).val=PlaneLayoutGridTables.input D := generated tr loops simple
  have hm := VisibilityOutline.edge_count (PlaneLayoutDrawing.bars (drawing D)) (degree_preserved (represents D) cub)
  have prep := generated_time tr loops simple hm
  change (draw n tr.left.val tr.right.val (tr.steps.map instruction) (ends g)).val=PlaneLayoutGridTables.input D at gen
  dsimp only [run]
  rw [gen]
  refine ⟨ready,spec,count,?_⟩
  rw [Nat.add_assoc]
  apply (Nat.add_le_add prep time).trans
  simpa only [P,FaceCost.P.atN,powP_at] using budgeted n

def ofShelling {g : Edges n m} {a b : Fin n} (ne : a≠b)
    {seen contour es steps} (shell : BitGridInputRestore.Shelling a b seen contour es steps)
    (all : ∀ u, u∈seen) (len : seen.length≤n)
    (covers : ∀ i, g i∈es ∨ ((g i).2,(g i).1)∈es) : Transcript g := by
  obtain ⟨ok,good,_,mem,edge,time⟩ := BitGridInputRestore.shelling_correct ne shell
  have clock := (State.build_correct _ (State.base a b ne) _ ok).2
  exact ⟨a,b,steps,ne,ok,fun u => (mem u).2 (all u),
    fun i => (covers i).elim (fun he => (edge _ he).1) (fun he => (edge _ he).2),
    clock.symm.le.trans (time.le.trans len)⟩

end MostLikelyDelaunay.GridInsertion.FromCanonical
