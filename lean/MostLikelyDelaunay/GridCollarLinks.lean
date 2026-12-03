-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredDisk

namespace MostLikelyDelaunay.GridCollarMesh

open GridTriangularCollar Node Side GridCollarCells
open GridDiskStars (graph)

variable {D V F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq F] (M : MapData D V F)

abbrev tip (p : D × Side) := start M (next p)

omit [DecidableEq D] [DecidableEq V] [DecidableEq F] in
theorem around_start (p : D × Side) : start M (around M p)=start M p := by
  simp only [around,←twin_reverses,twin_involutive]

theorem sector_triangle (p : D × Side) :
    physical M (opposite M p)={start M p,tip M p,tip M (around M p)} := by
  rw [physical_eq,twin_reverses]
  change {tip M p,start M (around M p),tip M (around M p)}=_
  rw [around_start,Finset.insert_comm]

theorem next_face (p : D × Side) : physical M (next p)=physical M p := by
  exact ((triangle_orbits M p (next p)).2 (.inr (.inl rfl))).symm

theorem onto_triangles (z : D × Fin 3) : ∃ p,physical M p=triangle M z := by
  obtain ⟨d,k⟩ := z
  fin_cases k
  · exact ⟨(d,ab),rfl⟩
  · exact ⟨(d,ac'),rfl⟩
  · exact ⟨(d,hc),rfl⟩

variable [Fintype D]

theorem adjacent_iff (a b : Node V D F) : graph (edges M) a b ↔ ∃ p,start M p=a ∧ tip M p=b := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    have left := (Finset.ext_iff.mp hp a).2 (by simp)
    have right := (Finset.ext_iff.mp hp b).2 (by simp)
    have ab : a≠b := by
      rintro rfl
      have sz := edge_size M p
      rw [hp] at sz; simp at sz
    change a∈({start M p,tip M p}:Finset _) at left
    change b∈({start M p,tip M p}:Finset _) at right
    simp only [Finset.mem_insert,Finset.mem_singleton] at left right
    rcases left with l|l <;> rcases right with r|r
    · exact (ab (l.trans r.symm)).elim
    · exact ⟨p,l.symm,r.symm⟩
    · exact ⟨opposite M p,(twin_reverses M p).trans l.symm,(around_start M p).trans r.symm⟩
    · exact (ab (l.trans r.symm)).elim
  · rintro ⟨p,rfl,rfl⟩
    exact adjacent M p

omit [Fintype D] in
private theorem at_vertex {a b c : Node V D F} (p : D × Side) (first : start M p=a)
    (set : {a,b,c}=physical M p) :
    ∃ q,start M q=a ∧ (b=tip M q ∧ c=tip M (around M q) ∨ c=tip M q ∧ b=tip M (around M q)) := by
  let q := opposite M (next (next p))
  have orig : start M q=a := (twin_reverses M _).trans ((congrArg (start M) (face_three p)).trans first)
  have aroundQ : around M q=p := by dsimp [around,q]; rw [twin_involutive,face_three]
  have tipQ : tip M q=start M (next (next p)) := around_start M _
  have ne₁ := face_vertices_distinct M p
  have ne₂ := face_vertices_distinct M (next p)
  have ne₃ := face_vertices_distinct M (next (next p))
  rw [face_three] at ne₃
  have contents (x : Node V D F) := Finset.ext_iff.mp (set.trans (physical_eq M p)) x
  refine ⟨q,orig,?_⟩
  rw [aroundQ,tipQ]
  change b=start M (next (next p)) ∧ c=start M (next p) ∨ c=start M (next (next p)) ∧ b=start M (next p)
  have hl := contents (start M (next p))
  have hr := contents (start M (next (next p)))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl hr
  grind

theorem triangle_star (a b c : Node V D F) :
    GridDiskStars.triangles (triangles M) a b c ↔ ∃ q,start M q=a ∧
      (b=tip M q ∧ c=tip M (around M q) ∨ c=tip M q ∧ b=tip M (around M q)) := by
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
    obtain ⟨p,hp⟩ := onto_triangles M z
    have set : {a,b,c}=physical M p := (hp.trans hz).symm
    have found : a∈physical M p := set ▸ (by simp)
    rw [physical_eq] at found
    simp only [Finset.mem_insert,Finset.mem_singleton] at found
    rcases found with eq|eq|eq
    · exact at_vertex M p eq.symm set
    · exact at_vertex M (next p) eq.symm (set.trans (next_face M p).symm)
    · exact at_vertex M (next (next p)) eq.symm (set.trans ((next_face M (next p)).trans (next_face M p)).symm)
  · rintro ⟨q,rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · apply Finset.mem_image.mpr
      exact ⟨_,Finset.mem_univ _,sector_triangle M q⟩
    · have s := sector_triangle M q
      rw [Finset.pair_comm (tip M q) (tip M (around M q))] at s
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,s⟩

end MostLikelyDelaunay.GridCollarMesh
