-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationModel

namespace MostLikelyDelaunay.RotationSemantics
open RotationModel PlaneEmbeddingForest PlaneEmbeddingSplice GridEdgeListProducer
open WordMachine PlaneEmbeddingXor

def names (b : RotationModel.Tree n) := (evs b).filterMap label
def pre (b : RotationModel.Tree n) := (spec 0 b).map Local.name

theorem names_tip (e : Port n) : names (.tip e)=[] := rfl
theorem names_node (v : Fin n) (l r : RotationModel.Tree n) :
    names (.node v l r)=v::(names l++(v::(names r++[v]))) := by
  simp [names,evs,label]

theorem name_mem (b : RotationModel.Tree n) (q : Fin n) : q∈names b ↔ q∈vertices b := by
  induction b with
  | tip=>simp [names_tip,vertices]
  | node v l r hl hr=>simp only [names_node,vertices,List.mem_cons,List.mem_append,
      Multiset.mem_add,Multiset.mem_singleton,hl,hr];tauto

theorem name_spec (b : RotationModel.Tree n) (p t : ℕ) : (spec p b).map Local.name=(spec t b).map Local.name := by
  cases b <;> rfl

theorem pre_node (v : Fin n) (l r : RotationModel.Tree n) : pre (.node v l r)=v::(pre l++pre r) := by
  simp only [pre,spec,List.map_cons,List.map_append,name_spec l v.val 0,name_spec r v.val 0]

theorem unique_visit (b : RotationModel.Tree n) (xs : List (Fin n)) (nd : (vertices b).Nodup)
    (fresh : ∀ v∈vertices b,v∉xs) :
    ((names b).reverse++xs).dedup=(pre b).reverse++xs.dedup := by
  induction b generalizing xs with
  | tip=>rfl
  | node v l r hl hr=>
    have H:({v}+(vertices l+vertices r)).Nodup:=by simpa only [vertices,add_assoc] using nd
    obtain ⟨_,nlr,out⟩:=Multiset.nodup_add.mp H
    obtain ⟨nl,nr,apart⟩:=Multiset.nodup_add.mp nlr
    have nm:v∉vertices l+vertices r:=Multiset.disjoint_left.mp out (by simp)
    have bot:=show ∀ u∈vertices l,u∉v::xs by
      intro u hu
      have a:u≠v:=by rintro rfl;exact nm (Multiset.mem_add.mpr (.inl hu))
      simp [a,fresh u (by simp [vertices,hu])]
    have top:=show ∀ u∈vertices r,u∉v::((names l).reverse++v::xs) by
      intro u hu
      have a:u≠v:=by rintro rfl;exact nm (Multiset.mem_add.mpr (.inr hu))
      have b:u∉names l:=fun z=>Multiset.disjoint_left.mp apart ((name_mem ..).mp z) hu
      simp [a,b,fresh u (by simp [vertices,hu])]
    have seen : v∈(names r).reverse++v::((names l).reverse++v::xs) := by simp
    have twice : v∈(names l).reverse++v::xs := by simp
    have fv:=fresh v (by simp [vertices])
    simp only [names_node,pre_node,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    rw [List.dedup_cons_of_mem seen,hr _ nr top,List.dedup_cons_of_mem twice,hl _ nl bot,
      List.dedup_cons_of_notMem fv]

def contour (P : Component n) := evs P.1++evs P.2
def records (P : Component n) := spec (peer P.2) P.1++spec (peer P.1) P.2

theorem all_keys (P : Component n) (h : (nodes P).Nodup) :
    ((((contour P).filterMap label).reverse.dedup).reverse)=(records P).map Local.name := by
  obtain ⟨hl,hr,apart⟩:=Multiset.nodup_add.mp h
  have disj : ∀ v∈vertices P.2,v∉(names P.1).reverse := by
    intro v hv h';exact Multiset.disjoint_left.mp apart ((name_mem ..).mp (List.mem_reverse.mp h')) hv
  have go:=unique_visit P.2 _ hr disj
  have done:=unique_visit P.1 [] hl (by simp)
  simp only [contour,List.filterMap_append,List.reverse_append]
  change (((names P.2).reverse++(names P.1).reverse).dedup).reverse=_
  rw [go]
  simp only [List.append_nil,List.dedup_nil] at done
  rw [done,List.reverse_append,List.reverse_reverse,List.reverse_reverse]
  simp only [records,List.map_append,name_spec P.1 (peer P.2) 0,name_spec P.2 (peer P.1) 0,pre]

theorem all_neighbours (P : Component n) (h:(nodes P).Nodup) (y : Local n) (hy:y∈records P) :
    near y.name (peer P.1) (contour P)=[y.left,y.right,y.parent] := by
  obtain ⟨hl,hr,apart⟩:=Multiset.nodup_add.mp h
  rw [contour,near_append,first_evs]
  rcases List.mem_append.mp hy with m|m
  · rw [neighbours _ _ y hl m,near_missing _ _ _ (Multiset.disjoint_left.mp apart (spec_member _ _ _ m)),List.append_nil]
  · rw [near_missing _ _ _ (Multiset.disjoint_left.mp apart.symm (spec_member _ _ _ m)),neighbours _ _ y hr m,List.nil_append]

theorem rows_eq (P : Component n) (x : Row (n+1)) :
    (records P).map (made x)=PlaneEmbeddingProducer.output x P := by
  rw [records,List.map_append,made_spec,made_spec];rfl

end MostLikelyDelaunay.RotationSemantics
