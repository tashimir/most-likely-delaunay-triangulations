-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankPlanes
import MostLikelyDelaunay.RankBoundary

namespace MostLikelyDelaunay.RankWalk
open IncirclePolynomial StabilityFaces TypeClassifier RankOrbit Reduction RankIncidence RankPlanes

private theorem next {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v w j : Fin n} (face:third F u v w) (sep : area p u v j/area p u v w<0) :
    ∃ z,third F u v z ∧ z≠w ∧ (∀ t,third F u v t ↔ t=w ∨ t=z) ∧
      plane (p u) (p v) (p w) (p j)<plane (p u) (p v) (p z) (p j) :=by
  classical
  obtain ⟨uv,uw,vw⟩:=distinct_of_third h face
  have nc:=(sites_of_face h).1.1
  have nw:=nc u v w uv uw vw
  have alt : ∃ z,third F u v z ∧ z≠w :=by
    by_contra! missing
    have bound : boundary F u v := ⟨uv,w,face,fun z hz=>missing z hz⟩
    rcases supporting h bound with ge|le
    · exact (not_lt_of_ge (div_nonneg (ge j) (ge w))) sep
    · exact (not_lt_of_ge (div_nonneg_of_nonpos (le j) (le w))) sep
  obtain ⟨z,fz,zw⟩:=alt
  obtain ⟨_,uz,vz⟩:=distinct_of_third h fz
  have nz:=nc u v z uv uz vz
  have opposite : ¬ (0<area p u v z ↔ 0<area p u v w) :=
    fun s=>zw (same_side h fz face s)
  have sides (t) : third F u v t ↔ t=w ∨ t=z :=by
    refine ⟨fun ft=>?_,fun ht=>ht.elim (fun e=>e ▸ face) (fun e=>e ▸ fz)⟩
    by_cases s:(0<area p u v t ↔ 0<area p u v w)
    · exact Or.inl (same_side h ft face s)
    · exact Or.inr (same_side h ft fz (by tauto))
  have positive : 0<area p u v j/area p u v z :=by
    rcases (div_neg_iff.mp sep) with ⟨hj,hw⟩|⟨hj,hw⟩
    · have hz:0<area p u v z :=by by_contra notpos; exact opposite ⟨fun x=>(notpos x).elim,fun x=>(hw.not_gt x).elim⟩
      exact div_pos hj hz
    · have hz:area p u v z<0 :=lt_of_le_of_ne (le_of_not_gt (fun zpos=>opposite ⟨fun _=>hw,fun _=>zpos⟩)) nz
      exact div_pos_of_neg_of_neg hj hz
  have below:=deficit h face uz vz zw.symm
  have diff:=import_plane (p u) (p v) (p w) (p z) (p j) nw nz
  exact ⟨z,fz,zw,sides,sub_pos.mp (diff.symm ▸ (mul_pos positive (sub_pos.mpr below)))⟩

private theorem cycle {n} {F : Faces n} {a b c : Fin n} (h:third F a b c) :third F b c a :=by
  have eqn : ({b,c,a}:Finset (Fin n))={a,b,c} :=by ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  simpa only [third,eqn] using h

theorem connected {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {a b : Fin n} (start : boundary F a b) (j : Fin n) : FromEdge F a b j :=by
  classical
  let H (t : Fin n×Fin n×Fin n) :=plane (p t.1) (p t.2.1) (p t.2.2) (p j)
  let reach :=FromEdge F a b
  let pool := Finset.univ.filter (fun t:Fin n×Fin n×Fin n =>
    third F t.1 t.2.1 t.2.2 ∧ reach t.1 ∧ reach t.2.1 ∧ reach t.2.2)
  obtain ⟨_,c,startFace,single⟩:=start
  have one (z) : third F a b z ↔ z=c :=⟨single _,fun e=>e ▸ startFace⟩
  have seed (u v w : Fin n) (fw : third F u v w) (ru:reach u) (rv:reach v) (rw':reach w) :
      (u,v,w)∈pool :=Finset.mem_filter.mpr ⟨Finset.mem_univ _,fw,ru,rv,rw'⟩
  obtain ⟨⟨u,v,w⟩,ht,mx⟩:=Finset.exists_max_image pool H ⟨_,
    seed a b c startFace .first .second (.one .first .second one)⟩
  obtain ⟨face,ru,rv,rw'⟩:=(Finset.mem_filter.mp ht).2
  by_contra missing
  have notj {z} (rz:reach z) : z≠j :=fun e=>missing (e ▸ rz)
  let A (u v w : Fin n) :=area p u v w
  obtain ⟨uv,uw,vw⟩:=distinct_of_third h face
  have nc:=(sites_of_face h).1.1
  have area0:=nc u v w uv uw vw
  have area1:=nc v w u vw uv.symm uw.symm
  have first : H (u,v,w)=H (v,w,u) :=cyclic _ _ _ _ area0
  have second : H (v,w,u)=H (w,u,v) :=cyclic _ _ _ _ area1
  have clash (U V W : Fin n) (rU : reach U) (rV : reach V) (rW : reach W)
      (fw:third F U V W) (eqn:H (U,V,W)=H (u,v,w)) (sep:A U V j/A U V W<0) : False :=by
    obtain ⟨z,fz,zw,sides,gain⟩:=next h fw sep
    have reachZ : reach z :=FromEdge.across rU rV rW zw sides
    have bound:=mx (U,V,z) (seed _ _ _ fz rU rV reachZ)
    exact (not_lt_of_ge (bound.trans_eq eqn.symm)) gain
  have below:=deficit h face (notj ru) (notj rv) (notj rw')
  obtain s|s|s:=separates (p u) (p v) (p w) (p j) area0 below
  · exact clash _ _ _ ru rv rw' face rfl s
  · exact clash _ _ _ rv rw' ru (cycle face) first.symm s
  · exact clash _ _ _ rw' ru rv (cycle (cycle face)) (first.trans second).symm s

end MostLikelyDelaunay.RankWalk
