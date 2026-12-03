-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.VoronoiType
import MostLikelyDelaunay.Parse
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.VoronoiMachine
open WordMachine LayoutCode BinaryOps DecoderBits
open Groups (fbin)
open VoronoiType (dual Diagram)
open GridTheorem (Halted)

abbrev FN := N × N × N

abbrev PN := N × N

abbrev VWire := List FN × List (FN × FN) × List PN

def fval (f : FN) : Face := (f.1.n,f.2.1.n,f.2.2.n)

def lab (f : FN) : Finset ℕ := DecoderBits.set (fval f)

def wire (D : VWire) : Diagram ℕ where
  vertices := (D.1.map lab).toFinset
  edges := (D.2.1.map (fun p => (lab p.1,lab p.2))).toFinset
  rays := (D.2.2.map (fun e => ({e.1.n,e.2.n} : Finset ℕ))).toFinset

def hit : Op (N × FN) ℕ :=
  Op.test injectN fst (snd.comp fst) (konst 1)
    (Op.test injectN fst (snd.comp (snd.comp fst)) (konst 1)
      (Op.test injectN fst (snd.comp (snd.comp snd)) (konst 1) (konst 0)))

def shared : Op (FN × FN) ℕ :=
  ((((fst.comp fst).pair snd).comp hit).add (((fst.comp (snd.comp fst)).pair snd).comp hit)).add
    (((fst.comp (snd.comp snd)).pair snd).comp hit)

def pickEdge : Op (FN × FN) (List (FN × FN)) :=
  Op.test injectNat shared (konst 2) ((var.pair (konst [])).comp cons) (konst [])

def rowEdges : Op (List FN × FN) (List (FN × FN)) := (snd.pair fst).comp pickEdge.flatE

def edgesOp : Op (List FN) (List (FN × FN)) := (var.pair var).comp rowEdges.flatE

def covers : Op (PN × FN) ℕ :=
  (((fst.comp fst).pair snd).comp hit).add (((fst.comp snd).pair snd).comp hit)

def pickCover : Op (PN × FN) (List FN) :=
  Op.test injectNat covers (konst 2) ((snd.pair (konst [])).comp cons) (konst [])

def multiplicity : Op (List FN × PN) ℕ := ((snd.pair fst).comp pickCover.flatE).comp length

def pickRay : Op (List FN × PN) (List PN) :=
  Op.test injectNat multiplicity (konst 1) ((snd.pair (konst [])).comp cons) (konst [])

def sides : Op FN (List PN) :=
  ((fst.pair (snd.comp fst)).pair (((fst.pair (snd.comp snd)).pair ((snd.pair (konst [])).comp cons)).comp
    cons)).comp cons

def rowRays : Op (List FN × FN) (List PN) := (fst.pair (snd.comp sides)).comp pickRay.flatE

def raysOp : Op (List FN) (List PN) := (var.pair var).comp rowRays.flatE

def voronoi : Op (List FN) VWire := var.pair (edgesOp.pair raysOp)

theorem mem_lab {a : ℕ} {A B C : N} : a ∈ lab (A,B,C) ↔ a=A.n ∨ a=B.n ∨ a=C.n := by
  simp [lab,DecoderBits.set,labels,fval]

theorem hit_val (a : N) (t : FN) : hit.val (a,t)=if a.n ∈ lab t then 1 else 0 := by
  obtain ⟨A,B,C⟩:=t
  change (if a=A then 1 else if a=B then 1 else if a=C then 1 else 0)=_
  have e (X : N) : a=X ↔ a.n=X.n := ⟨fun h=>h ▸ rfl,fun h=>by cases a;cases X;simp_all⟩
  simp only [mem_lab,e]
  split_ifs <;> simp_all

private theorem card_inter (l : List ℕ) (nd : l.Nodup) (X : Finset ℕ) :
    (l.toFinset ∩ X).card=(l.map (fun a=>if a ∈ X then 1 else 0)).sum := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,List.map_cons,List.sum_cons,←ih nd.2]
    by_cases h : a ∈ X
    · rw [Finset.insert_inter_of_mem h,Finset.card_insert_of_notMem
        (fun m=>nd.1 (List.mem_toFinset.mp (Finset.mem_inter.mp m).1))]
      simp only [h,↓reduceIte]
      omega
    · rw [Finset.insert_inter_of_notMem h]
      simp only [h,↓reduceIte,Nat.zero_add]

theorem shared_val (s t : FN) (nd : (labels (fval s)).Nodup) :
    shared.val (s,t)=(lab s ∩ lab t).card := by
  obtain ⟨A,B,C⟩:=s
  change hit.val (A,t)+hit.val (B,t)+hit.val (C,t)=_
  rw [lab,DecoderBits.set,card_inter _ nd]
  simp only [hit_val,labels,fval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem covers_iff (e : PN) (u : FN) : covers.val (e,u)=2 ↔ ({e.1.n,e.2.n} : Finset ℕ) ⊆ lab u := by
  change hit.val (e.1,u)+hit.val (e.2,u)=2 ↔ _
  rw [Finset.insert_subset_iff,Finset.singleton_subset_iff,hit_val,hit_val]
  split_ifs <;> simp_all

theorem mem_edges {vs : List FN} {p : FN × FN} :
    p ∈ edgesOp.val vs ↔ p.1 ∈ vs ∧ p.2 ∈ vs ∧ shared.val p=2 := by
  obtain ⟨s,t⟩:=p
  change (s,t) ∈ vs.flatMap (fun a=>vs.flatMap (fun b=>if shared.val (a,b)=2 then [(a,b)] else [])) ↔ _
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,b,hb,m⟩
    split_ifs at m with h
    · obtain ⟨rfl,rfl⟩ : s=a ∧ t=b := by simpa using m
      exact ⟨ha,hb,h⟩
    · simp at m
  · rintro ⟨hs,ht,h⟩
    exact ⟨s,hs,t,ht,by simp [h]⟩

private theorem flatMap_pick {α : Type*} (p : α → Prop) [DecidablePred p] (l : List α) :
    l.flatMap (fun u=>if p u then [u] else [])=l.filter (fun u=>decide (p u)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.flatMap_cons,List.filter_cons,ih]
    split_ifs <;> simp_all

theorem multiplicity_val (vs : List FN) (nd : (vs.map lab).Nodup) (e : PN) :
    multiplicity.val (vs,e)=((vs.map lab).toFinset.filter (fun u=>({e.1.n,e.2.n} : Finset ℕ) ⊆ u)).card := by
  change (vs.flatMap (fun u=>if covers.val (e,u)=2 then [u] else [])).length=_
  rw [flatMap_pick,List.filter_congr (q:=fun u=>decide (({e.1.n,e.2.n} : Finset ℕ) ⊆ lab u))
    (fun u _=>by simp only [covers_iff])]
  have h1 : (vs.filter (fun u=>decide (({e.1.n,e.2.n} : Finset ℕ) ⊆ lab u))).length=
      ((vs.map lab).filter (fun u=>decide (({e.1.n,e.2.n} : Finset ℕ) ⊆ u))).length := by
    rw [List.filter_map,List.length_map]
    rfl
  rw [h1,←List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simp only [decide_eq_true_eq]

theorem mem_rays {vs : List FN} {e : PN} :
    e ∈ raysOp.val vs ↔ ∃ t ∈ vs, e ∈ sides.val t ∧ multiplicity.val (vs,e)=1 := by
  change e ∈ vs.flatMap (fun t=>(sides.val t).flatMap
    (fun a=>if multiplicity.val (vs,a)=1 then [a] else [])) ↔ _
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨t,ht,a,ha,m⟩
    split_ifs at m with h
    · obtain rfl : e=a := by simpa using m
      exact ⟨t,ht,ha,h⟩
    · simp at m
  · rintro ⟨t,ht,he,h⟩
    exact ⟨t,ht,e,he,by simp [h]⟩

theorem sides_val (A B C : N) : sides.val (A,B,C)=[(A,B),(A,C),(B,C)] := rfl

private theorem side_card {t : FN} (nd : (labels (fval t)).Nodup) {e : PN} (he : e ∈ sides.val t) :
    ({e.1.n,e.2.n} : Finset ℕ).card=2 := by
  obtain ⟨A,B,C⟩:=t
  rw [sides_val] at he
  simp only [labels,fval,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> exact Finset.card_pair (by tauto)

private theorem side_sub {t : FN} {e : PN} (he : e ∈ sides.val t) : ({e.1.n,e.2.n} : Finset ℕ) ⊆ lab t := by
  obtain ⟨A,B,C⟩:=t
  rw [sides_val] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rw [mem_lab]
  rcases he with rfl|rfl|rfl <;> dsimp only at hz <;> omega

private theorem exists_side (t : FN) {x y : ℕ} (hx : x ∈ lab t) (hy : y ∈ lab t) (hxy : x≠y) :
    ∃ e ∈ sides.val t, ({e.1.n,e.2.n} : Finset ℕ)={x,y} := by
  obtain ⟨A,B,C⟩:=t
  rw [mem_lab] at hx hy
  rw [sides_val]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first
    | exact absurd rfl hxy
    | exact ⟨(A,B),by simp,rfl⟩ | exact ⟨(A,B),by simp,Finset.pair_comm _ _⟩
    | exact ⟨(A,C),by simp,rfl⟩ | exact ⟨(A,C),by simp,Finset.pair_comm _ _⟩
    | exact ⟨(B,C),by simp,rfl⟩ | exact ⟨(B,C),by simp,Finset.pair_comm _ _⟩

theorem diagram_eq {α : Type*} {V W : Diagram α} (h1 : V.vertices=W.vertices) (h2 : V.edges=W.edges)
    (h3 : V.rays=W.rays) : V=W := by
  cases V
  cases W
  simp_all

theorem wire_edges (V : List FN) (E : List (FN × FN)) (R : List PN) :
    (wire (V,E,R)).edges=(E.map (fun p=>(lab p.1,lab p.2))).toFinset := rfl

theorem wire_rays (V : List FN) (E : List (FN × FN)) (R : List PN) :
    (wire (V,E,R)).rays=(R.map (fun e=>({e.1.n,e.2.n} : Finset ℕ))).toFinset := rfl

theorem voronoi_val (vs : List FN) : voronoi.val vs=(vs,edgesOp.val vs,raysOp.val vs) := rfl

theorem wire_voronoi (vs : List FN) (distinct : ∀ t ∈ vs, (labels (fval t)).Nodup) (nd : (vs.map lab).Nodup) :
    wire (voronoi.val vs)=dual (vs.map lab).toFinset := by
  rw [voronoi_val]
  refine diagram_eq rfl ?_ ?_
  · ext ⟨u,w⟩
    rw [wire_edges,VoronoiType.mem_edges,List.mem_toFinset,List.mem_map]
    simp only [List.mem_toFinset,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s,t⟩,m,rfl,rfl⟩
      obtain ⟨hs,ht,h⟩:=mem_edges.mp m
      exact ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,(shared_val s t (distinct s hs)).symm.trans h⟩
    · rintro ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,h⟩
      exact ⟨(s,t),mem_edges.mpr ⟨hs,ht,(shared_val s t (distinct s hs)).trans h⟩,rfl,rfl⟩
  · ext E
    rw [wire_rays,VoronoiType.mem_rays,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨e,m,rfl⟩
      obtain ⟨t,ht,he,one⟩:=mem_rays.mp m
      exact ⟨side_card (distinct t ht) he,(multiplicity_val vs nd e).symm.trans one⟩
    · rintro ⟨two,one⟩
      obtain ⟨x,y,hxy,rfl⟩:=Finset.card_eq_two.mp two
      obtain ⟨u,hu⟩:=Finset.card_eq_one.mp one
      have mem : u ∈ (vs.map lab).toFinset.filter (fun u=>({x,y} : Finset ℕ) ⊆ u) := by
        rw [hu]
        exact Finset.mem_singleton_self u
      rw [Finset.mem_filter,List.mem_toFinset,List.mem_map] at mem
      obtain ⟨⟨t,ht,rfl⟩,sub⟩:=mem
      obtain ⟨e,he,eq⟩:=exists_side t (sub (by simp)) (sub (by simp)) hxy
      refine ⟨e,mem_rays.mpr ⟨t,ht,he,?_⟩,eq⟩
      rw [multiplicity_val vs nd e,eq]
      exact one

def spell : Op (ℕ × FN) (List N) :=
  ((snd.comp fst).pair (((snd.comp (snd.comp fst)).pair (((snd.comp (snd.comp snd)).pair (konst [])).comp
    cons)).comp cons)).comp cons

def flatten : Op (List FN) (List N) := ((konst (0:ℕ)).pair var).comp spell.flatE

def primalOp : Op VWire (List N) := fst.comp flatten

theorem flatten_val (vs : List FN) : flatten.val vs=(FaceWire.fields (vs.map fval)).map N.mk := by
  change vs.flatMap (fun t=>[t.1,t.2.1,t.2.2])=_
  induction vs with
  | nil=>rfl
  | cons t vs ih=>
    rw [List.flatMap_cons,ih]
    rfl

def forward : Machine := Compose.machine Parse.faceMachine voronoi.tm

def backward : Machine := primalOp.tm

theorem forward_ok (r : Word) {fs : List Face} (h : (FaceWire.decode r).val=some fs) :
    (execute forward r []).val=enc (voronoi.val (fs.map fbin)) := by
  rw [forward,Compose.exact_result,Parse.faces_ok r h,voronoi.run]

theorem backward_ok (D : VWire) : (execute backward (enc D) []).val=FaceWire.encode (D.1.map fval) := by
  rw [backward,primalOp.run]
  change enc (flatten.val D.1)=_
  rw [flatten_val,Parse.binary_list]
  rfl

theorem lab_fbin (fs : List Face) : (fs.map fbin).map lab=fs.map set := by
  simp only [List.map_map]
  rfl

theorem forward_dual (r : Word) {fs : List Face} (h : (FaceWire.decode r).val=some fs)
    (distinct : ∀ f ∈ fs, (labels f).Nodup) (nd : (fs.map set).Nodup) :
    ∃ D : VWire, (execute forward r []).val=enc D ∧ wire D=dual (faceSet fs) ∧ D.1.map fval=fs := by
  refine ⟨voronoi.val (fs.map fbin),forward_ok r h,?_,?_⟩
  · rw [wire_voronoi _ (fun t ht=>?_) (by rw [lab_fbin];exact nd),lab_fbin]
    · rfl
    · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp ht
      exact distinct f hf
  · change (fs.map fbin).map fval=fs
    simp only [List.map_map]
    exact List.map_id' fs

theorem backward_faces (D : VWire) :
    (FaceWire.decode (execute backward (enc D) []).val).val=some (D.1.map fval) ∧
      faceSet (D.1.map fval)=(wire D).vertices ∧ ((D.1.map fval).map set)=D.1.map lab := by
  rw [backward_ok,FaceWire.round_trip]
  refine ⟨rfl,?_,?_⟩ <;> simp only [faceSet,List.map_map] <;> rfl

theorem clocked (m : Machine) : ∃ C k : ℕ, ∀ w : Word,
    Halted (CellHalting.routine m) w (C*(w.length+1)^k) (execute m w []).val ∧
    (execute m w []).val.length ≤ C*(w.length+1)^k := by
  obtain ⟨C₁,k₁,steps⟩ := CellHalting.polynomial_steps m
  obtain ⟨C₂,k₂,size⟩ := cost m
  refine ⟨C₁+C₂,max k₁ k₂,fun w => ?_⟩
  have grow (C k : ℕ) (hk : k ≤ max k₁ k₂) (hC : C ≤ C₁+C₂) :
      C*(w.length+1)^k ≤ (C₁+C₂)*(w.length+1)^(max k₁ k₂) :=
    Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
  obtain ⟨n,z,le,path,halt,e⟩ := steps w []
  have hs := size w []
  rw [List.length_nil,Nat.add_zero] at le hs
  refine ⟨⟨n,z,le.trans (grow C₁ k₁ (le_max_left ..) (Nat.le_add_right ..)),path,halt,e⟩,?_⟩
  exact ((Nat.le_add_right _ _).trans hs).trans (grow C₂ k₂ (le_max_right ..) (Nat.le_add_left ..))

theorem forward_time : ∃ C k : ℕ, ∀ (r : Word) (fs : List Face), (FaceWire.decode r).val=some fs →
    Halted (CellHalting.routine forward) r (C*(r.length+1)^k) (enc (voronoi.val (fs.map fbin))) ∧
      (enc (voronoi.val (fs.map fbin))).length ≤ C*(r.length+1)^k := by
  obtain ⟨C,k,h⟩:=clocked forward
  exact ⟨C,k,fun r fs ok=>by rw [←forward_ok r ok];exact h r⟩

theorem backward_time : ∃ C k : ℕ, ∀ D : VWire,
    Halted (CellHalting.routine backward) (enc D) (C*((enc D).length+1)^k)
      (FaceWire.encode (D.1.map fval)) := by
  obtain ⟨C,k,h⟩:=clocked backward
  exact ⟨C,k,fun D=>by rw [←backward_ok D];exact (h (enc D)).1⟩

end MostLikelyDelaunay.VoronoiMachine
