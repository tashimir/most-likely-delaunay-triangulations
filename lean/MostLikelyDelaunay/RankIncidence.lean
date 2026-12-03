-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankTypes
import MostLikelyDelaunay.StabilityGeneric

namespace MostLikelyDelaunay.RankIncidence
open IncirclePolynomial StabilityFaces StabilityGeneric TypeClassifier RankOrbit Reduction

noncomputable def height (a b z : Point) :=(z.1-a.1)*(z.1-b.1)+(z.2-a.2)*(z.2-b.2)

theorem identity (a b c d : Point) :
    incircle a b c d=height a b c*orient a b d-height a b d*orient a b c :=by
  unfold incircle height orient normSq
  ring

theorem empty_iff {n : ℕ} (p : Fin n→Point) {u v w : Fin n} (nz : area p u v w≠0) :
    EmptyAt p u v w ↔ ∀ z, (height (p u) (p v) (p w)/area p u v w)*area p u v z≤height (p u) (p v) (p z) :=by
  have f (z) : area p u v w*test p u v w z=
      (area p u v w)^2*((height (p u) (p v) (p w)/area p u v w)*area p u v z-height (p u) (p v) (p z)) :=by
    rw [show test p u v w z=height (p u) (p v) (p w)*area p u v z-height (p u) (p v) (p z)*area p u v w from identity ..]
    field_simp
  simp only [EmptyAt,f]
  apply forall_congr'
  intro z
  exact ⟨fun h=>sub_nonpos.mp (nonpos_of_mul_nonpos_right h (sq_pos_of_ne_zero nz)),
    fun h=>mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)⟩

theorem sites_of_face {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F) :
    (NoCollinear p ∧ NoCocircular p) ∧ F=LocalFaces.labelledTriangles p Finset.univ :=by
  classical
  rw [geometric] at h
  split at h
  · rename_i g
    exact ⟨g,(Option.some.inj h).symm⟩
  · contradiction

theorem distinct_of_third {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v w : Fin n} (face : third F u v w) : u≠v ∧ u≠w ∧ v≠w := by
  classical
  obtain ⟨_,eqn⟩:=sites_of_face h
  rw [third,eqn] at face
  have size:=(Finset.mem_filter.mp face).2.1
  change ({u,v,w}:Finset (Fin n)).card=3 at size
  constructor
  · rintro rfl
    rw [show ({u,u,w}:Finset (Fin n))={u,w} by ext;simp] at size
    have le:=Finset.card_le_two (a:=u) (b:=w)
    omega
  constructor
  · rintro rfl
    rw [show ({u,v,u}:Finset (Fin n))={u,v} by ext;simp;tauto] at size
    have le:=Finset.card_le_two (a:=u) (b:=v)
    omega
  · rintro rfl
    rw [show ({u,v,v}:Finset (Fin n))={u,v} by ext;simp] at size
    have le:=Finset.card_le_two (a:=u) (b:=v)
    omega

theorem same_side {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v w z : Fin n} (fw : third F u v w) (fz : third F u v z)
    (sgn : (0<area p u v w ↔ 0<area p u v z)) : w=z :=by
  obtain ⟨⟨orient,inc⟩,eqn⟩:=sites_of_face h
  obtain ⟨uv,uw,vw⟩:=distinct_of_third h fw
  obtain ⟨_,uz,vz⟩:=distinct_of_third h fz
  have aw:=orient u v w uv uw vw
  have az:=orient u v z uv uz vz
  have t1:=((triangle_iff p aw).1 (eqn ▸ fw)) z
  have t2:=((triangle_iff p az).1 (eqn ▸ fz)) w
  have flip : test p u v z w = -test p u v w z :=by
    simp only [test,identity]
    ring
  rw [flip] at t2
  by_contra ne
  have nz:=inc u v w z uv uw uz vw vz ne
  rcases lt_or_gt_of_ne aw with hn|hp
  · have hz:area p u v z<0 := lt_of_le_of_ne (le_of_not_gt (fun e=>hn.not_gt (sgn.mpr e))) az
    have lo:=nonneg_of_mul_nonpos_right t1 hn
    have hi:=nonneg_of_mul_nonpos_right t2 hz
    exact nz (le_antisymm (by linarith) lo)
  · have hz:=sgn.mp hp
    have hi:=nonpos_of_mul_nonpos_right t1 hp
    have lo:=nonpos_of_mul_nonpos_right t2 hz
    exact nz (le_antisymm hi (by linarith))

private theorem positive_boundary {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v w : Fin n} (unique : ∀ z,third F u v z ↔ z=w) (sign : 0<area p u v w) :
    ∀ z,0≤area p u v z :=by
  classical
  obtain ⟨_,eqn⟩:=sites_of_face h
  let A (z:Fin n):=area p u v z
  let H (z:Fin n):=height (p u) (p v) (p z)
  let slope (z:Fin n):=H z/A z
  have yes:third F u v w:=(unique _).2 rfl
  have feasible : ∀ z,slope w*A z≤H z := (empty_iff p sign.ne').1
    ((triangle_iff p sign.ne').1 (eqn ▸ yes))
  let neg:=Finset.univ.filter (fun z=>A z<0)
  intro y
  by_contra! bad
  have mem : y∈neg :=by simpa [neg,A] using bad
  obtain ⟨d,hd,highest⟩:=Finset.exists_max_image neg slope ⟨y,mem⟩
  have ad:A d<0 :=(Finset.mem_filter.mp hd).2
  have sk:slope d≤slope w :=(div_le_iff_of_neg ad).mpr (by simpa only [mul_comm] using feasible d)
  have next : ∀ z,slope d*A z≤H z :=by
    intro z
    by_cases up:0≤A z
    · exact (mul_le_mul_of_nonneg_right sk up).trans (feasible z)
    · have az:=lt_of_not_ge up
      have ord:=highest z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩)
      exact (div_le_iff_of_neg az).mp ord
  have hit:third F u v d :=by
    change {u,v,d}∈F
    rw [eqn,triangle_iff p ad.ne,empty_iff p ad.ne]
    exact next
  have same: d=w := (unique d).1 hit
  have atW:A w<0 :=same ▸ ad
  exact sign.not_gt atW

theorem area_swap {n} (p : Fin n→Point) (u v j : Fin n) : area p v u j= -area p u v j :=by
  unfold area IncirclePolynomial.orient
  ring

theorem side_swap {n} (p : Fin n→Point) (u v j : Fin n) : area p u j v= -area p u v j :=by
  unfold area IncirclePolynomial.orient
  ring

theorem supporting {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v : Fin n} (hull : boundary F u v) :
    (∀ z,0≤area p u v z) ∨ (∀ z,area p u v z≤0) :=by
  obtain ⟨uv,w,face,uni⟩:=hull
  have eqn (z) : third F u v z ↔ z=w :=⟨uni _,fun e=>e ▸ face⟩
  obtain ⟨_,uw,vw⟩:=distinct_of_third h face
  have aw:=(sites_of_face h).1.1 u v w uv uw vw
  rcases lt_or_gt_of_ne aw with lo|hi
  · have e (z) : third F v u z ↔ z=w :=by simpa only [third,Finset.insert_comm v u] using eqn z
    have neg:=positive_boundary h e (show 0<area p v u w by rw [area_swap];linarith)
    exact Or.inr (fun z=>by have t:=neg z;rw [area_swap] at t;linarith)
  · exact Or.inl (positive_boundary h eqn hi)

theorem two_boundary_neighbours {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    (u : Fin n) : ∃ l r,∀ v,boundary F u v→v=l ∨ v=r :=by
  classical
  let left (v:Fin n):=boundary F u v ∧ ∀ z,0≤area p u v z
  let right (v:Fin n):=boundary F u v ∧ ∀ z,area p u v z≤0
  have eqLeft (v w) (hv:left v) (hw:left w) : v=w :=by
    by_contra neq
    have nz:=(sites_of_face h).1.1 u v w hv.1.1 hw.1.1 neq
    have a:=hv.2 w
    have b:=hw.2 v
    rw [side_swap p u v w] at b
    exact nz (by linarith)
  have eqRight (v w) (hv:right v) (hw:right w) : v=w :=by
    by_contra neq
    have nz:=(sites_of_face h).1.1 u v w hv.1.1 hw.1.1 neq
    have a:=hv.2 w
    have b:=hw.2 v
    rw [side_swap p u v w] at b
    exact nz (by linarith)
  let choice (P : Fin n→Prop) :=if e:∃ v,P v then e.choose else u
  have pick {P : Fin n→Prop} (unique:∀ v w,P v→P w→v=w) {z} (hz:P z) : z=choice P :=by
    have ex:∃ v,P v:=⟨z,hz⟩
    dsimp only [choice]
    rw [dite_eq_left ex]
    exact unique _ _ hz ex.choose_spec
  refine ⟨choice left,choice right,fun v hv=>?_⟩
  exact (supporting h hv).elim (fun pos=>Or.inl (pick eqLeft ⟨hv,pos⟩))
    (fun neg=>Or.inr (pick eqRight ⟨hv,neg⟩))

end MostLikelyDelaunay.RankIncidence
