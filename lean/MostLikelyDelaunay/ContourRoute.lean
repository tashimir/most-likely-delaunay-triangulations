-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VertexContour

namespace MostLikelyDelaunay.ContourRoute
open PlaneEmbeddingSplice PlaneEmbeddingForest VertexContour WordMachine

theorem occurs (d : Port n) (b : Branch (Fin n) (Port n)) : tip d ∈ tour b ↔ d∈ports b := by
  induction b with
  | tip a=>simp [tour,ports,(token_injective n).eq_iff]
  | node v l r hl hr=>
    have distinct : tip d ≠ node v := by intro h;cases h
    simp [tour,ports,distinct,hl,hr]

private theorem missing (d : Port n) (b back : Branch (Fin n) (Port n))
    (h : reroot d b back=none) : tip d ∉ tour b := by
  intro present
  obtain ⟨u,h'⟩:=reroot_complete d b back ((occurs d b).mp present)
  rw [h] at h'
  contradiction

theorem rerooted (d : Port n) (b back out : Branch (Fin n) (Port n))
    (h : reroot d b back=some out) :
    ∃ pre post : List Word,tour b=pre++tip d::post ∧ tip d∉pre ∧ tour out=post++tour back++pre := by
  induction b generalizing back out with
  | tip a=>
    by_cases ha:d=a
    · subst a
      have hb:back=out:=by simpa [reroot] using h
      subst out
      exact ⟨[],[],rfl,by simp,by simp⟩
    · simp [reroot,ha] at h
  | node v l r hl hr=>
    have distinct : tip d ≠ node v := by intro h';cases h'
    cases first:reroot d l (.node v r back) with
    | some s=>
      have so:s=out:=by simpa [reroot,first] using h
      subst s
      obtain ⟨a,b',split,miss,path⟩:=hl _ _ first
      exact ⟨node v::a,b'++[node v]++tour r++[node v],by simp [tour,split,List.append_assoc],
        by simp [distinct,miss],by simpa only [tour,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using path⟩
    | none=>
      have res:reroot d r (.node v back l)=some out:=by simpa [reroot,first] using h
      obtain ⟨a,b',split,miss,path⟩:=hr _ _ res
      have missL:=missing _ _ _ first
      exact ⟨[node v]++tour l++[node v]++a,b'++[node v],by simp [tour,split,List.append_assoc],
        by simp [distinct,miss,missL],by simpa only [tour,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using path⟩

theorem cut_at_port (d : Port n) (P : Component n) (out : Branch (Fin n) (Port n))
    (h : PlaneEmbeddingSplice.cut d P=some out) :
    ∃ pre post : List Word,tour P.1++tour P.2=pre++tip d::post ∧ tip d∉pre ∧ tour out=post++pre := by
  cases l:reroot d P.1 P.2 with
  | some s=>
    have so:s=out:=by simpa [PlaneEmbeddingSplice.cut,l] using h
    subst s
    obtain ⟨a,b,split,miss,path⟩:=rerooted _ _ _ _ l
    exact ⟨a,b++tour P.2,by simp [split,List.append_assoc],miss,by simpa [List.append_assoc] using path⟩
  | none=>
    have rr:reroot d P.2 P.1=some out:=by simpa [PlaneEmbeddingSplice.cut,l] using h
    obtain ⟨a,b,split,miss,path⟩:=rerooted _ _ _ _ rr
    exact ⟨tour P.1++a,b,by simp [split,List.append_assoc],by simp [missing _ _ _ l,miss],
      by simpa [List.append_assoc] using path⟩

end MostLikelyDelaunay.ContourRoute
