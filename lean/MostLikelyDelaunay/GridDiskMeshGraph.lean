-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskResidualMesh
import MostLikelyDelaunay.GridDiskFill

namespace MostLikelyDelaunay.GridDiskMeshGraph
open GridDiskStars GridDiskCycleColours SimpleGraph

variable {V : Type} [DecidableEq V] (M : Mesh V)
abbrev Vertex := {v : V // v∈M.vertices}
abbrev Edge := {e : Finset V // e∈M.edges}

private theorem pair_exists (e : Edge M) :
    ∃ x y : Vertex M,x≠y ∧ e.val={x.val,y.val} := by
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp (M.edgeSize _ e.property)
  have hu : u∈M.vertices := M.edgeVerts _ e.property (eq ▸ (by simp))
  have hv : v∈M.vertices := M.edgeVerts _ e.property (eq ▸ (by simp))
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,fun h => ne (congrArg Subtype.val h),eq⟩

noncomputable def endpoints (e : Edge M) : Vertex M × Vertex M := by
  let p := pair_exists M e
  exact (Classical.choose p,Classical.choose (Classical.choose_spec p))

theorem endpoints_spec (e : Edge M) : (endpoints M e).1≠(endpoints M e).2 ∧
    e.val={((endpoints M e).1).val,((endpoints M e).2).val} :=
  Classical.choose_spec (Classical.choose_spec (pair_exists M e))

def underlying : SimpleGraph (Vertex M) where
  Adj a b := graph M.edges a.val b.val
  symm := ⟨fun a b h => by simpa only [graph,Finset.pair_comm b.val a.val] using h⟩
  loopless := ⟨fun a h => by have k := M.edgeSize _ h; simp at k⟩

theorem connected (seed : Vertex M) : (underlying M).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=underlying M)).mpr
  refine ⟨seed,fun v => ?_⟩
  have route := M.connected _ seed.property _ v.property
  have lift {z : V} (p : Relation.ReflTransGen (graph M.edges) seed.val z) :
      ∀ hz : z∈M.vertices,(underlying M).Reachable seed ⟨z,hz⟩ := by
    induction p with
    | refl => exact fun _ => .rfl
    | @tail b c _ last ih =>
      intro hc
      have hb : b∈M.vertices := M.edgeVerts _ last (by simp)
      exact (ih hb).trans (Adj.reachable (G:=underlying M) (u:=⟨b,hb⟩) (v:=⟨c,hc⟩) last)
  exact lift route v.property

noncomputable def data : GraphData (Vertex M) (Edge M) where
  ends := endpoints M
  star v := (Finset.univ.filter (fun e : Edge M => v.val∈e.val)).toList
  nodup _ := Finset.nodup_toList _
  atVertex v e := by
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [(endpoints_spec M e).2]
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff]
  uniqueEdge := by
    intro a b h
    apply Subtype.ext
    rw [(endpoints_spec M a).2,(endpoints_spec M b).2]
    rcases Sym2.eq_iff.mp h with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    exact Finset.pair_comm ..

theorem represented (a b : Vertex M) : (underlying M).Adj a b ↔
    ∃ e,s(a,b)=s(((data M).ends e).1,((data M).ends e).2) := by
  change {a.val,b.val}∈M.edges ↔ _
  constructor
  · intro mem
    let e : Edge M := ⟨{a.val,b.val},mem⟩
    refine ⟨e,?_⟩
    have eq := (endpoints_spec M e).2
    change ({a.val,b.val}:Finset V)={((endpoints M e).1).val,((endpoints M e).2).val} at eq
    have lo := Finset.ext_iff.mp eq a.val
    have hi := Finset.ext_iff.mp eq b.val
    have different : a≠b := by
      rintro rfl
      have card := M.edgeSize _ mem
      simp at card
    apply Sym2.eq_iff.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at lo hi
    change (a=(endpoints M e).1 ∧ b=(endpoints M e).2) ∨ (a=(endpoints M e).2 ∧ b=(endpoints M e).1)
    simp only [Subtype.ext_iff] at different ⊢
    grind
  · rintro ⟨e,h⟩
    change s(a,b)=s((endpoints M e).1,(endpoints M e).2) at h
    have mem := e.property
    rw [(endpoints_spec M e).2] at mem
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem
    · simpa only [Finset.pair_comm] using mem

end MostLikelyDelaunay.GridDiskMeshGraph
