-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskStarIncidence
import MostLikelyDelaunay.GridDiskConnectivity

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type} [DecidableEq V]

structure Mesh (V : Type) [DecidableEq V] where
  vertices : Finset V
  edges : Finset (Finset V)
  faces : Finset (Finset V)
  edgeSize : ∀ e∈edges,e.card=2
  faceSize : ∀ f∈faces,f.card=3
  edgeVerts : ∀ e∈edges,e⊆vertices
  faceVerts : ∀ f∈faces,f⊆vertices
  closed : ∀ f∈faces, ∀ a∈f, ∀ b∈f, a≠b → graph edges a b
  connected : ∀ u∈vertices, ∀ v∈vertices, Relation.ReflTransGen (graph edges) u v
  euler : vertices.card+faces.card=edges.card+1

theorem erase_graph (E : Finset (Finset V)) (z a b : V) :
    graph (remainder E z) a b ↔ avoid (graph E) z a b := by
  simp [graph,remainder,avoid,eq_comm]

theorem erase_triangles (F : Finset (Finset V)) (z a b c : V) :
    triangles (remainder F z) a b c ↔ erase (triangles F) z a b c := by
  simp [triangles,remainder,erase,eq_comm]

omit [DecidableEq V] in
private theorem simple_side {x a b : V} {xs : List V} (sp : (x::xs).Nodup)
    (adj : path x xs a b) : a≠b := by
  induction xs generalizing x with
  | nil => exact adj.elim
  | cons y ys ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp sp
    rcases adj with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|tail
    · exact fun e => no (e ▸ List.mem_cons_self)
    · exact fun e => no (e ▸ List.mem_cons_self)
    · exact ih rest tail

def erase_ear (M : Mesh V) (z l : V) (ns : List V) (present : z∈M.vertices)
    (nb : ∀ u, graph M.edges z u ↔ u∈l::ns)
    (sp : (l::ns).Nodup) (away : z∉l::ns)
    (atZ : Link (triangles M.faces) z (path l ns)) : Mesh V where
  vertices := M.vertices.erase z
  edges := remainder M.edges z
  faces := remainder M.faces z
  edgeSize e h := M.edgeSize e (Finset.mem_filter.mp h).1
  faceSize f h := M.faceSize f (Finset.mem_filter.mp h).1
  edgeVerts e he v hv := by
    obtain ⟨old,no⟩ := Finset.mem_filter.mp he
    exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ hv),M.edgeVerts e old hv⟩
  faceVerts f hf v hv := by
    obtain ⟨old,no⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ hv),M.faceVerts f old hv⟩
  closed f hf a ha b hb ne := by
    obtain ⟨old,no⟩ := Finset.mem_filter.mp hf
    exact (erase_graph _ _ _ _).2 ⟨M.closed f old a ha b hb ne,fun eq => no (eq ▸ ha),fun eq => no (eq ▸ hb)⟩
  connected u hu v hv := by
    obtain ⟨uz,u0⟩ := Finset.mem_erase.mp hu
    obtain ⟨vz,v0⟩ := Finset.mem_erase.mp hv
    have sym (a b : V) (adj : graph M.edges a b) : graph M.edges b a := by
      simpa only [graph,Finset.pair_comm b a] using adj
    have irr (v : V) (loop : graph M.edges v v) : False := by
      have h := M.edgeSize _ loop; simp at h
    have conn := bypass sym irr away (fun w e => (nb w).1 e) (fun a b adj => M.closed _
      ((atZ a b).2 adj) a (by simp) b (by simp) (simple_side sp adj)) uz vz (M.connected _ u0 _ v0)
    exact Relation.ReflTransGen.mono (fun a b h => (erase_graph M.edges z a b).2 h) u v conn
  euler := by
    have pos := Finset.card_pos.mpr ⟨z,present⟩
    have h := (euler_from_links M.edges M.faces z l ns M.edgeSize M.faceSize nb atZ sp away M.vertices.card M.euler pos).2.2
    simpa only [Finset.card_erase_of_mem present] using h

end MostLikelyDelaunay.GridDiskStars
