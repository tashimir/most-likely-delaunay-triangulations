-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelNext
import MostLikelyDelaunay.GridDiskPeelScan

namespace MostLikelyDelaunay.GridDiskPeel
open GridContourPeeling GridDiskFan GridDiskStars BitGridInputBoundary
variable {V : Type} [DecidableEq V] {R : V→List V} {a b : V}

def Represents (edges : List (V × V)) (G : V→V→Prop) :=
  ∀ u v,G u v ↔ (u,v)∈edges ∨ (v,u)∈edges

private theorem base_edges {active : List V} {M : Mesh V} (D : Disk a b R active [a,b] M) :
    Represents [(a,b)] (graph M.edges) := by
  have edge := D.contourEdges a b (show contour [a,b] a b from .inl (.inl ⟨rfl,rfl⟩))
  intro u v
  simp only [List.mem_singleton,Prod.mk.injEq]
  constructor
  · intro uv
    have hu := D.terminal rfl u ((D.vertices u).2 (M.edgeVerts _ uv (by simp)))
    have hv := D.terminal rfl v ((D.vertices v).2 (M.edgeVerts _ uv (by simp)))
    have ne : u≠v := fun e => no_loop M v (e ▸ uv)
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact edge
    · exact symmetry M _ _ edge

private theorem restore_edges {E : List (V×V)} {M N : Mesh V} {peers : List V} {z : V}
    (pres : Represents E (graph N.edges))
    (neigh : ∀ v,v∈peers ↔ graph M.edges z v)
    (res : ∀ u v,graph N.edges u v ↔ avoid (graph M.edges) z u v) :
    Represents (E++peers.map (fun v => (z,v))) (graph M.edges) := by
  intro u v
  have star (x y : V) : (x,y)∈peers.map (fun w => (z,w)) ↔ x=z ∧ y∈peers := by
    simp [eq_comm,and_comm]
  simp only [List.mem_append,star]
  constructor
  · intro uv
    by_cases uz : u=z
    · exact .inl (.inr ⟨uz,(neigh _).2 (uz ▸ uv)⟩)
    by_cases vz : v=z
    · exact .inr (.inr ⟨vz,(neigh _).2 (symmetry M _ _ (vz ▸ uv))⟩)
    rcases (pres u v).1 ((res u v).2 ⟨uv,uz,vz⟩) with h|h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
  · rintro ((orig|⟨rfl,p⟩)|(orig|⟨rfl,p⟩))
    · exact ((res ..).1 ((pres ..).2 (.inl orig))).1
    · exact (neigh _).1 p
    · exact ((res ..).1 ((pres ..).2 (.inr orig))).1
    · exact symmetry M _ _ ((neigh _).1 p)

theorem Disk.peel (nc : Noncrossing a b R) {active outer : List V} {M : Mesh V}
    (D : Disk a b R active outer M) (fuel : ℕ) (enough : active.length≤fuel) :
    ∃ out : Certified a b outer, GridContourPeeling.peel a b R fuel active outer=some out ∧
      (∀ v,v∈out.seen ↔ v∈active) ∧ Represents out.edges (graph M.edges) := by
  induction fuel generalizing active outer M with
  | zero =>
    obtain ⟨mid,h⟩ := D.boundary
    have v := D.included a (by rw [h]; simp)
    have pos := List.length_pos_of_mem v
    omega
  | succ k ih =>
    by_cases ends : outer=[a,b]
    · subst outer
      have subset := D.terminal rfl
      rw [GridContourPeeling.peel]
      split <;> try contradiction
      refine ⟨⟨⟨[a,b],[(a,b)],[]⟩,BitGridInputRestore.Shelling.base⟩,rfl,?_,base_edges D⟩
      intro v
      constructor
      · exact D.included v
      · intro hv; rcases subset v hv with rfl|rfl <;> simp
    · obtain ⟨s,mid,chosen⟩ := scan_total D nc ends
      obtain ⟨member,valid⟩ := scan_selected chosen
      have alive := frame_present_active D member
      have form : s.outline=outer := by simpa using frames_sound [] outer member
      let c := cut s mid
      have old : c.old=outer := (before_eq ..).trans form
      have fan := selected_fan D form valid
      obtain ⟨N,after,res⟩ := successor (old.symm ▸ D) fan
      let small := (s.before++[s.left])++(mid++s.right::s.after)
      have same : c.new=small := by simp [small,c,cut,Cut.new]
      have kEnough : (active.erase s.centre).length≤k := by
        rw [List.length_erase_of_mem alive]; omega
      obtain ⟨tail,tailFound,seen,edges⟩ := ih (same ▸ after) kEnough
      have fresh : s.centre∉tail.seen := fun h => ((erase_active D.labels ..).1 ((seen _).1 h)).2 rfl
      let peers := (R s.centre).filter (fun w => decide (w∈active))
      have cover : ∀ w∈peers,w∈s.left::(mid++[s.right]) := by
        intro w hw; exact (fan.forward _).1 (by simpa [cut,peers,filtered,alive] using hw)
      have real : scan (fun v => (R v).filter (fun w => decide (w∈active))) outer=some (s,mid) :=
        (scan_ungated D).trans chosen
      rw [GridContourPeeling.peel]
      simp only [ends,dite_false]
      change ∃ out, (do
        let (f,m) ← scan (fun v => (R v).filter (fun w => decide (w∈active))) outer
        _) = some out ∧ _
      rw [real]
      dsimp only [Bind.bind,Option.bind]
      split <;> try contradiction
      change ∃ out, (do
        let t ← GridContourPeeling.peel a b R k (active.erase s.centre) small
        _) = some out ∧ _
      rw [tailFound]
      dsimp only [Bind.bind,Option.bind]
      split <;> try contradiction
      refine ⟨_,rfl,?_,?_⟩
      · intro v
        change v∈s.centre::tail.seen ↔ v∈active
        rw [List.mem_cons,seen,erase_active D.labels]
        by_cases eq : v=s.centre <;> simp_all
      · apply restore_edges edges _ res
        intro v; simpa [cut,peers,filtered,alive] using D.edges s.centre v

omit [DecidableEq V] in
theorem shell_seen_nodup {seen outer : List V} {es steps}
    (hp : a≠b) (sh : BitGridInputRestore.Shelling a b seen outer es steps) : seen.Nodup := by
  induction sh with
  | base => simpa using hp
  | reinsert _ fresh _ ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

theorem Disk.peel_at_length (nc : Noncrossing a b R) {active outer : List V} {M : Mesh V}
    (D : Disk a b R active outer M) :
    ∃ out : Certified a b outer, GridContourPeeling.peel a b R active.length active outer=some out ∧
      out.seen.Perm active ∧ Represents out.edges (graph M.edges) := by
  obtain ⟨out,executed,labels,edges⟩ := D.peel nc active.length le_rfl
  exact ⟨out,executed,(List.perm_ext_iff_of_nodup (shell_seen_nodup D.poles out.sound) D.labels).2 labels,edges⟩

end MostLikelyDelaunay.GridDiskPeel
