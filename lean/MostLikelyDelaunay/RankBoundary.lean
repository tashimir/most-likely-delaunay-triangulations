-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankIncidence

namespace MostLikelyDelaunay.RankBoundary
open IncirclePolynomial StabilityFaces StabilityGeneric TypeClassifier RankOrbit
open Reduction RankIncidence

private theorem spare {n : ℕ} (hn : 3≤n) (u v : Fin n) : ∃ w : Fin n,w≠u ∧ w≠v :=by
  have cap:=Finset.card_le_two (a:=u) (b:=v)
  have less:({u,v}:Finset (Fin n)).card<(Finset.univ : Finset (Fin n)).card :=by rw [Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨w,_,h⟩:=Finset.exists_mem_notMem_of_card_lt_card less
  exact ⟨w,by simpa using h⟩

theorem boundary_of_support {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    (hn:3≤n) {u v : Fin n} (uv:u≠v)
    (pos:∀ {j : Fin n},j≠u→j≠v→0<area p u v j) : boundary F u v :=by
  classical
  have eqn:=(sites_of_face h).2
  let pool:=Finset.univ.filter (fun z=>z≠u ∧ z≠v)
  let k (z : Fin n):=height (p u) (p v) (p z)/area p u v z
  obtain ⟨t,tu,tv⟩:=spare hn u v
  obtain ⟨w,hw,minimal⟩:=Finset.exists_min_image pool k ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tu,tv⟩⟩
  obtain ⟨wu,wv⟩:=(Finset.mem_filter.mp hw).2
  have aw:=pos wu wv
  have feasible : EmptyAt p u v w :=by
    apply (empty_iff p aw.ne').2
    intro z
    by_cases zu:z=u
    · subst z
      simp [area,orient,height]
    by_cases zv:z=v
    · subst z
      rw [show area p u v v=0 by unfold area orient;ring]
      simp [height]
    exact (le_div_iff₀ (pos zu zv)).mp (minimal z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zu,zv⟩))
  have face:third F u v w :=eqn.symm ▸ (triangle_iff p aw.ne').2 feasible
  refine ⟨uv,w,face,?_⟩
  intro z other
  obtain ⟨_,uz,vz⟩:=distinct_of_third h other
  exact same_side h other face ⟨fun _=>aw,fun _=>pos uz.symm vz.symm⟩

theorem exists_edge {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    (hn:3≤n) (xDistinct : Function.Injective (fun i=>(p i).1)) :
    ∃ u v, boundary F u v :=by
  classical
  obtain ⟨⟨gen,_⟩,eqn⟩:=sites_of_face h
  let origin : Fin n:=⟨0,by omega⟩
  obtain ⟨u,_,bottom⟩:=Finset.exists_min_image Finset.univ (fun i=>(p i).1) ⟨origin,Finset.mem_univ _⟩
  let rest:=Finset.univ.erase u
  have dx {j : Fin n} (ju:j≠u) : 0<(p j).1-(p u).1 :=by
    have le:=bottom j (Finset.mem_univ _)
    exact sub_pos.mpr (lt_of_le_of_ne le (fun e=>ju (xDistinct e).symm))
  let slope (j : Fin n):=((p j).2-(p u).2)/((p j).1-(p u).1)
  obtain ⟨j,ju,_⟩:=spare hn u u
  obtain ⟨v,hv,lowest⟩:=Finset.exists_min_image rest slope ⟨j,Finset.mem_erase.mpr ⟨ju,Finset.mem_univ _⟩⟩
  have vu:v≠u :=(Finset.mem_erase.mp hv).1
  have pos {j : Fin n} (ju:j≠u) (jv:j≠v) : 0<area p u v j :=by
    have ge:=lowest j (Finset.mem_erase.mpr ⟨ju,Finset.mem_univ _⟩)
    have eq0:=gen u v j vu.symm ju.symm jv.symm
    have div:= (div_le_div_iff₀ (dx vu) (dx ju)).mp ge
    unfold area orient at eq0 ⊢
    exact lt_of_le_of_ne (by linarith) eq0.symm
  exact ⟨u,v,boundary_of_support h hn vu.symm pos⟩

end MostLikelyDelaunay.RankBoundary
