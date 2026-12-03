-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PackedCombine
import MostLikelyDelaunay.CutLookup
import MostLikelyDelaunay.RootRange
import MostLikelyDelaunay.GridDiskPackedDrawing

namespace MostLikelyDelaunay.Packed
open WordMachine BuildCircuit PackedBase GridEdgeListProducer GridComponentSeparation
open GridDiskPacked
open CompilePair (pairWord)
open CompileLists (pack)
open CompileUnary (tally)
open ForestFromEdges (vertex)

private def query := (input.R.pair input.L).apply (CutLookup.machine [])
private def ctx := (input.R.apply PackedCombine.machine).pair (input.L.apply RootRange.machine)
def machine := (ctx.apply (MapEnv.machine query.machine)).machine

theorem lookups (n : ℕ) (cs : List Table) :
    (execute machine (pairWord (tally n) (bank cs)) []).val=
      pack (fun v : Fin n=>(((combine cs 0).lookup v.val).map coord).getD []) (List.finRange n) := by
  let out (v : Fin n):=(((combine cs 0).lookup v.val).map coord).getD []
  have q (_ : Unit) (v : Fin n) :
      (execute query.machine (pairWord (table (combine cs 0)) (vertex v)) []).val=out v := by
    rw [query.correct]
    simp only [query,val_apply,val_pair,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true]
    have inj : Function.Injective tally := by
      intro a b eq
      simpa only [tally,List.length_replicate] using congrArg List.length eq
    exact CutLookup.exact_word tally inj coord v.val (combine cs 0) []
  rw [machine,Wire.correct]
  simp only [ctx,val_apply,val_pair,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,
    PackedCombine.combined,RootRange.exact_range]
  exact (MapEnv.exact_map (fun (_:Unit)=>table (combine cs 0)) vertex out
    (fun _ v=>v) query.machine q () (List.finRange n)).trans (by simp [out])

private theorem ordered (xs : List α) (f : α→Option β) (enc : β→Word) (ys : List β)
    (ok : xs.mapM f=some ys) :
    pack (fun v=>((f v).map enc).getD []) xs=pack enc ys := by
  induction xs generalizing ys with
  | nil=>cases Option.some.inj ok; rfl
  | cons x xs ih=>
    cases hx:f x with
    | none=>simp [List.mapM_cons,hx] at ok
    | some y=>
      cases h:xs.mapM f with
      | none=>simp [List.mapM_cons,hx,h] at ok
      | some tail=>
        have val:y::tail=ys:=by simpa [List.mapM_cons,hx,h] using ok
        subst ys
        change pairWord (((f x).map enc).getD []) _=pairWord (enc y) _
        simp only [hx,Option.map_some,Option.getD_some]
        exact congrArg (pairWord (enc y)) (ih _ h)

theorem positions (es : List (PlaneEmbeddingForest.Port n)) (cs : List Table) (ps : List Coord)
    (tables : (roots es).mapM (fun v=>do
      let rs←GridEdgeListProducer.rotation es v
      GridEdgeListProducer.component n rs)=some cs)
    (ok : GridEdgeListProducer.positions es=some ps) :
    (execute machine (pairWord (tally n) (bank cs)) []).val=pack coord ps := by
  change (Option.bind ((roots es).mapM (fun v=>do
    let rs←GridEdgeListProducer.rotation es v
    GridEdgeListProducer.component n rs)) fun bs=>(List.finRange n).mapM
    (fun v=>(combine bs 0).lookup v.val))=some ps at ok
  rw [tables] at ok
  exact (lookups n cs).trans (ordered _ _ _ ps ok)

theorem coordinates (n : ℕ) (cs : List Table) (p : Fin n→Coord)
    (hit : ∀ v : Fin n,(combine cs 0).lookup v.val=some (p v)) :
    (execute machine (pairWord (tally n) (bank cs)) []).val=pack coord (List.ofFn p) := by
  rw [lookups,List.ofFn_eq_map]
  unfold pack
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro v _
  simp only [hit,Option.map_some,Option.getD_some,Function.comp_apply]

theorem drawing {g : RoutingInput.Edges n m} {cs : List Table} (P : Pieces g cs) :
    (execute machine (pairWord (tally n) (bank cs)) []).val=pack coord (List.ofFn P.point) :=
  coordinates n cs P.point P.lookup

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.Packed
