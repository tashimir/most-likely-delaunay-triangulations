-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskEuler

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type} [DecidableEq V]

private theorem in_sides {x : V} {xs : List V} {a b : V} (h : path x xs a b) :
    ({a,b}:Finset V)∈sides x xs := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|e
    · exact List.mem_cons_self
    · rw [Finset.pair_comm]; exact List.mem_cons_self
    · exact .tail _ (ih e)

private theorem from_sides {x : V} {xs : List V} {e : Finset V} (h : e∈sides x xs) :
    ∃ a b, e={a,b} ∧ path x xs a b := by
  induction xs generalizing x with
  | nil => simp [sides] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨x,y,rfl,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨a,b,rfl,p⟩ := ih e
      exact ⟨a,b,rfl,Or.inr p⟩

def graph (E : Finset (Finset V)) (a b : V) := ({a,b}:Finset V)∈E
def triangles (F : Finset (Finset V)) (a b c : V) := insert a {b,c} ∈ F

theorem incident_edges (E : Finset (Finset V)) (z l : V) (xs : List V)
    (pairs : ∀ e∈E, e.card=2) (neighbours : ∀ v, graph E z v ↔ v∈l::xs) :
    lowerStar E z=(l::xs).toFinset.image (fun v => {z,v}) := by
  ext e; constructor
  · intro he
    obtain ⟨h,hz⟩ := Finset.mem_filter.mp he
    have single : (e.erase z).card=1 := by
      have := Finset.card_erase_add_one hz; have := pairs e h; omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp single
    have er : ({z,v}:Finset V)=e := by rw [←hv,Finset.insert_erase hz]
    exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr ((neighbours v).1 (show {z,v}∈E by rwa [er])),er⟩
  · intro he
    obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(neighbours v).2 (List.mem_toFinset.mp h),by simp⟩

theorem incident_triangles (F : Finset (Finset V)) (z l : V) (xs : List V)
    (triples : ∀ f∈F, f.card=3) (link : Link (triangles F) z (path l xs)) :
    lowerStar F z=(sides l xs).toFinset.image (insert z) := by
  ext f; constructor
  · intro hf
    obtain ⟨h,hz⟩ := Finset.mem_filter.mp hf
    have two : (f.erase z).card=2 := by
      have := Finset.card_erase_add_one hz; have := triples f h; omega
    obtain ⟨a,b,_,eq⟩ := Finset.card_eq_two.mp two
    have er : insert z {a,b}=f := by rw [←eq,Finset.insert_erase hz]
    have adj : path l xs a b := (link a b).1 (show insert z {a,b}∈F by rwa [er])
    exact Finset.mem_image.mpr ⟨{a,b},List.mem_toFinset.mpr (in_sides adj),er⟩
  · intro he
    obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,b,rfl,adj⟩ := from_sides (List.mem_toFinset.mp h)
    exact Finset.mem_filter.mpr ⟨(link _ _).2 adj,by simp⟩

theorem euler_from_links (E F : Finset (Finset V)) (z l : V) (xs : List V)
    (pairs : ∀ e∈E, e.card=2) (triples : ∀ f∈F, f.card=3)
    (neighbours : ∀ v, graph E z v ↔ v∈l::xs) (link : Link (triangles F) z (path l xs))
    (distinct : (l::xs).Nodup) (away : z∉l::xs) (vertices : ℕ)
    (euler : vertices+F.card=E.card+1) (present : 0<vertices) :
    (lowerStar E z).card=xs.length+1 ∧ (lowerStar F z).card=xs.length ∧
    (vertices-1)+(remainder F z).card=(remainder E z).card+1 :=
  disk_euler E F z l xs distinct away (incident_edges E z l xs pairs neighbours)
    (incident_triangles F z l xs triples link) vertices euler present

end MostLikelyDelaunay.GridDiskStars
