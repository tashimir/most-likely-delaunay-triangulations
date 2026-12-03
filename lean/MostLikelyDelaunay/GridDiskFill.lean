-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskArcCut
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MostLikelyDelaunay.GridDiskFill
open SimpleGraph GridDiskCycleColours GridDiskWalkColours

variable {E V F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]

theorem fill (G : GraphData V E) (P : SimpleGraph V) (connected : P.Connected)
    (represented : ∀ a b,P.Adj a b ↔ ∃ e,s(a,b)=s((G.ends e).1,(G.ends e).2))
    (sides : E → F × F) (outer : F)
    (rings : ∀ v,∃ x,Flanks sides x (G.star v) x)
    (dual : ∀ a b,Relation.EqvGen (fun x y => ∃ e,sides e=(x,y)) a b)
    (euler : Fintype.card V+Fintype.card F=Fintype.card E+2)
    {z es} (walk : Trail G z es z) : ∃ col,jump sides col=mark es := by
  classical
  obtain ⟨T,sub,tree⟩ := connected.exists_isTree_le
  let inside (e : E) := T.Adj (G.ends e).1 (G.ends e).2
  let label (e : {i // inside i}) : T.edgeSet := ⟨s((G.ends e.val).1,(G.ends e.val).2),e.property⟩
  have inj : Function.Injective label := by
    intro a b h
    exact Subtype.ext (G.uniqueEdge (congrArg Subtype.val h))
  have onto : Function.Surjective label := by
    rintro ⟨e,mem⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have adj : T.Adj a b := mem
      obtain ⟨f,eq⟩ := (represented _ _).1 (sub adj)
      have hit : inside f := by
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact adj
        · exact adj.symm
      exact ⟨⟨f,hit⟩,Subtype.ext eq.symm⟩
  have tree_card := Fintype.card_congr (Equiv.ofBijective label ⟨inj,onto⟩)
  rw [SimpleGraph.card_edgeSet] at tree_card
  have nt := tree.card_edgeFinset
  let K := {i : E // ¬inside i}
  let J := Fintype.equivFin K
  let H := Fintype.equivFin F
  let newSide (e : E) := (H (sides e).1,H (sides e).2)
  let k := Fintype.card K
  have count : Fintype.card F=k+1 := by
    have q := Fintype.card_subtype_compl inside
    change k=Fintype.card E-Fintype.card {i // inside i} at q
    have incl : Fintype.card {i // inside i}≤Fintype.card E := Fintype.card_subtype_le _
    omega
  have eqv (a b : F) : Relation.EqvGen (fun x y => ∃ e,newSide e=(x,y)) (H a) (H b) := by
    induction dual a b with
    | rel x y edge =>
      obtain ⟨e,eq⟩ := edge
      exact .rel _ _ ⟨e,by simp [newSide,eq]⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  obtain ⟨c,col⟩ := cycle_colours G newSide (H outer) T tree.isAcyclic (fun i : Fin k => (J.symm i).val)
    (fun e he => ⟨J ⟨e,he⟩,by simp⟩) count (fun c => local_even G sides rings (c ∘ H))
    (fun a b => by simpa using eqv (H.symm a) (H.symm b)) (mark es) (closed_even G walk)
  exact ⟨c ∘ H,col⟩

end MostLikelyDelaunay.GridDiskFill
