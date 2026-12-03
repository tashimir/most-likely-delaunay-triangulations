-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildModel
import MostLikelyDelaunay.CutLookup

namespace MostLikelyDelaunay.BuildStep
open WordMachine BuildCircuit CompilePair CompileStructural CompileLists
open ForestFromEdges (vertex vertex_injective)
open ForestWalkCore (edge feed fed)
open BuildRows BuildModel
open VertexContour (piece)
open GridForest PlaneEmbeddingForest

private def inspect (b : Bool) := (((input.R.side b).pair input.L).apply (CutLookup.machine []))
private def merged (m : Machine) := (input.R.pair ((inspect true).R.pair (inspect false).R)).apply m
private def params (m : Machine) := (inspect true).L.pair ((inspect false).L.pair (merged m))
private def step (m : Machine) := ((params m).pair input.L).apply BuildRows.machine

def machine (m : Machine) := feed CompilePair.join (step m).machine

theorem reads (es T : Edges (Fin n)) (deg : ∀ v,(atVertex es v).length=3) (e : Port n) (b : Bool) :
    (inspect b).val (pairWord (pack row (rows es T)) (edge vertex e))=
      value (key T (if b then e.1 else e.2),atWord es T (if b then e.1 else e.2)) := by
  have atv (v : Fin n) := CutLookup.exact_some vertex (vertex_injective n) value v
    (rows es T) _ (lookup es T deg v) []
  cases b <;> simp only [inspect,val_apply,val_pair,Wire.R,Wire.L,val_side,val_input,
    proj,edge,prod,ite_true,Bool.false_eq_true,ite_false] <;> apply atv

theorem exact_step (m : Machine)
    (joins : ∀ (n : ℕ) (e : Port n) (P Q S : Component n),
      PlaneEmbeddingSplice.join e e.swap P Q=some S →
      (execute m (pairWord (edge vertex e) (pairWord (piece P) (piece Q))) []).val=piece S)
    (es T : Edges (Fin n)) (e : Port n) (deg : ∀ v,(atVertex es v).length=3)
    (sub : ∀ x∈e::T,x∈es) (forest : Forest (e::T)) :
    (execute (machine m) (pack row (rows es T)) (edge vertex e)).val=pack row (rows es (e::T)) := by
  obtain ⟨P,Q,S,hP,hQ,j⟩:=merge_exists es T e deg sub forest
  let X:=pairWord (pack row (rows es T)) (edge vertex e)
  have a:(inspect true).val X=pairWord (vertex (key T e.1)) (piece P):=by
    simpa only [X,ite_true,atWord,hP,Option.map_some,Option.getD_some,value,prod,id_eq] using reads es T deg e true
  have b:(inspect false).val X=pairWord (vertex (key T e.2)) (piece Q):=by
    simpa only [X,Bool.false_eq_true,ite_false,atWord,hQ,Option.map_some,Option.getD_some,value,prod,id_eq] using reads es T deg e false
  have l:input.L.val X=pack row (rows es T):=by simp only [Wire.L,val_side,val_input,X,proj,ite_true]
  have r:input.R.val X=edge vertex e:=by simp only [Wire.R,val_side,val_input,X,proj,Bool.false_eq_true,ite_false]
  have z:(merged m).val X=piece S:=by
    rw [merged,val_apply,val_pair,r,val_pair,val_side,val_side,a,b,proj,proj]
    exact joins n e P Q S j
  have p:(params m).val X=row (key T e.1,key T e.2,piece S):=by
    rw [params,val_pair,val_pair,val_side,val_side,a,b,z,proj,proj]
    rfl
  rw [machine,fed,join_ok,(step m).correct]
  change (step m).val X=_
  rw [step,val_apply,val_pair,p,l,refresh_table]
  cases forest with
  | join _ _ _ apart=>rw [refresh_eq es T e apart hP hQ j]

end MostLikelyDelaunay.BuildStep
