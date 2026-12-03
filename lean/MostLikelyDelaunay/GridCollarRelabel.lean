-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredChartedDisk

namespace MostLikelyDelaunay.GridCollarRelabel
open GridDiskStars GridDiskFan

variable {V W : Type} [DecidableEq V] [DecidableEq W] (g : V ↪ W)

def cells (s : Finset (Finset V)) := s.map (Finset.mapEmbedding g).toEmbedding

theorem pair (s : Finset (Finset V)) (a b : V) :
    graph (cells g s) (g a) (g b) ↔ graph s a b := by
  change {g a,g b}∈cells g s ↔ {a,b}∈s
  rw [show ({g a,g b}:Finset W)=({a,b}:Finset V).map g by simp]
  exact Finset.mem_map' _

theorem triple (s : Finset (Finset V)) (a b c : V) :
    triangles (cells g s) (g a) (g b) (g c) ↔ triangles s a b c := by
  change {g a,g b,g c}∈cells g s ↔ {a,b,c}∈s
  rw [show ({g a,g b,g c}:Finset W)=({a,b,c}:Finset V).map g by simp]
  exact Finset.mem_map' _

def rename (K : Mesh V) : Mesh W where
  vertices := K.vertices.map g
  edges := cells g K.edges
  faces := cells g K.faces
  edgeSize := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.card_map _).trans (K.edgeSize _ he)
  faceSize := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.card_map _).trans (K.faceSize _ he)
  edgeVerts := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
    exact Finset.map_subset_map.mpr (K.edgeVerts e he)
  faceVerts := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
    exact Finset.map_subset_map.mpr (K.faceVerts e he)
  closed := by
    rintro _ h a ha b hb diff
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hb
    exact (pair g _ _ _).2 (K.closed e he _ ((Finset.mem_map' g).1 ha) _ ((Finset.mem_map' g).1 hb) (fun eq => diff (congrArg g eq)))
  connected := by
    rintro a ha b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hb
    exact (K.connected a ((Finset.mem_map' g).1 ha) b ((Finset.mem_map' g).1 hb)).lift g (fun _ _ edge => (pair g _ _ _).2 edge)
  euler := by simpa [cells] using K.euler

omit [DecidableEq V] [DecidableEq W] in
theorem path_map (x : V) (xs : List V) (a b : V) :
    path (g x) (xs.map g) (g a) (g b) ↔ path x xs a b := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [path,side,ih]

theorem link_map (s : Finset (Finset V)) (u x : V) (xs : List V)
    (link : Link (triangles s) u (path x xs)) :
    Link (triangles (cells g s)) (g u) (path (g x) (xs.map g)) := by
  intro a b
  have image_of_triangle {c : W} {h : Finset W} (face : h∈cells g s) (mem : c∈h) :
      ∃ v,g v=c := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp face
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp mem
    exact ⟨v,rfl⟩
  have image_of_path {c : W} (h : c∈g x::xs.map g) : ∃ v,g v=c := by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨x,rfl⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact ⟨v,rfl⟩
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := image_of_triangle h (by simp : a∈({g u,a,b}:Finset W))
    obtain ⟨b,rfl⟩ := image_of_triangle h (by simp : b∈({g u,g a,b}:Finset W))
    exact (path_map g _ _ _ _).2 ((link _ _).1 ((triple g s _ _ _).1 h))
  · intro h
    obtain ⟨ha,hb⟩ := endpoints h
    obtain ⟨a,rfl⟩ := image_of_path ha
    obtain ⟨b,rfl⟩ := image_of_path hb
    exact (triple g s _ _ _).2 ((link _ _).2 ((path_map g _ _ _ _).1 h))

theorem inner_map {s : Finset (Finset V)} {u : V} {ns : List V} (chart : Interior (triangles s) u ns) :
    Interior (triangles (cells g s)) (g u) (ns.map g) := by
  obtain ⟨x,xs,rfl,link⟩ := chart
  exact ⟨g x,xs.map g,rfl,by simpa [ring] using link_map g s u x (xs++[x]) link⟩

theorem outer_map {s : Finset (Finset V)} {u l r : V} {ns : List V} (chart : Exterior (triangles s) u ns l r) :
    Exterior (triangles (cells g s)) (g u) (ns.map g) (g l) (g r) := by
  obtain ⟨mid,order,link⟩ := chart
  have move {ns : List V} (h : Sector l r ns mid) : Sector (g l) (g r) (ns.map g) (mid.map g) := by
    obtain ⟨pre,post,rfl,h⟩ := h
    exact ⟨pre.map g,post.map g,by simp,by simpa using congrArg (List.map g) h⟩
  exact ⟨mid.map g,order.imp move (fun h => by simpa using move h),
    by simpa using link_map g s u l (mid++[r]) link⟩

end MostLikelyDelaunay.GridCollarRelabel
