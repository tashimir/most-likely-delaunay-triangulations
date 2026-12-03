-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.LocalFaces
import MostLikelyDelaunay.Reduction

namespace MostLikelyDelaunay.ComplementsHullEdges
open IncirclePolynomial LocalCircumdisk LocalFaces

def Generic {L : Type*} (loc : L → Point) : Prop :=
  (∀ a b c,a≠b → a≠c → b≠c → orient (loc a) (loc b) (loc c)≠0) ∧
  (∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → incircle (loc a) (loc b) (loc c) (loc d)≠0)

def HullEdge {L : Type*} (loc : L → Point) (i j : L) : Prop :=
  (∀ k,k≠i → k≠j → 0<orient (loc i) (loc j) (loc k)) ∨
  (∀ k,k≠i → k≠j → orient (loc i) (loc j) (loc k)<0)

noncomputable def through {L : Type*} [Fintype L] [DecidableEq L] (loc : L → Point) (i j : L) :
    Finset (Finset L) :=
  (labelledTriangles loc Finset.univ).filter (fun F=>i∈F ∧ j∈F)

noncomputable def power (a b p : Point) : ℝ := (p.1-a.1)*(p.1-b.1)+(p.2-a.2)*(p.2-b.2)

theorem incircle_power (a b c d : Point) :
    incircle a b c d=power a b c*orient a b d-power a b d*orient a b c := by
  unfold incircle orient normSq power
  ring

private theorem le_of_pos {s x y : ℝ} (hs : 0<s) (h : s*(x-y)≤0) : x≤y := by
  by_contra c
  exact (not_le.2 (mul_pos hs (sub_pos.2 (lt_of_not_ge c)))) h

private theorem ge_of_neg {s x y : ℝ} (hs : s<0) (h : s*(x-y)≤0) : y≤x := by
  by_contra c
  exact (not_le.2 (mul_pos_of_neg_of_neg hs (sub_neg.2 (lt_of_not_ge c)))) h

private theorem of_pos {s x y : ℝ} (hs : 0<s) (h : x≤y) : s*(x-y)≤0 := by nlinarith

private theorem of_neg {s x y : ℝ} (hs : s<0) (h : y≤x) : s*(x-y)≤0 := by nlinarith

theorem one_iff {L : Type*} [DecidableEq L] (O : Finset L) (hO : O.Nonempty) (σ τ : L → ℝ)
    (ne : ∀ l∈O,σ l≠0) (inj : Set.InjOn τ O) {_ : DecidablePred (fun k=>∀ l∈O,σ l*(τ k-τ l)≤0)} :
    (O.filter (fun k=>∀ l∈O,σ l*(τ k-τ l)≤0)).card=1 ↔ (∀ l∈O,0<σ l) ∨ (∀ l∈O,σ l<0) := by
  constructor
  · intro one
    obtain ⟨k,hk⟩:=Finset.card_eq_one.1 one
    have kmem : k∈O.filter (fun k=>∀ l∈O,σ l*(τ k-τ l)≤0) := by rw [hk];exact Finset.mem_singleton_self k
    obtain ⟨kO,Dk⟩:=Finset.mem_filter.1 kmem
    have only (m : L) (mO : m∈O) (Dm : ∀ l∈O,σ l*(τ m-τ l)≤0) : m=k := by
      have : m∈O.filter (fun k=>∀ l∈O,σ l*(τ k-τ l)≤0) := Finset.mem_filter.2 ⟨mO,Dm⟩
      rw [hk] at this
      exact Finset.mem_singleton.1 this
    by_contra both
    push Not at both
    obtain ⟨⟨p,pO,pσ⟩,⟨q,qO,qσ⟩⟩:=both
    have pσ' : σ p<0 := lt_of_le_of_ne pσ (ne p pO)
    have qσ' : 0<σ q := lt_of_le_of_ne qσ (ne q qO).symm
    rcases lt_or_gt_of_ne (ne k kO) with kn | kp
    ·
      let P:=O.filter (fun l=>0<σ l)
      have hP : P.Nonempty := ⟨q,Finset.mem_filter.2 ⟨qO,qσ'⟩⟩
      obtain ⟨m,mP,mmin⟩:=P.exists_min_image τ hP
      obtain ⟨mO,mσ⟩:=Finset.mem_filter.1 mP
      have Dm : ∀ l∈O,σ l*(τ m-τ l)≤0 := by
        intro l lO
        rcases lt_or_gt_of_ne (ne l lO) with ln | lp
        · have h1 : τ l≤τ k := ge_of_neg ln (Dk l lO)
          have h2 : τ k≤τ m := le_of_pos mσ (by have:=Dk m mO;linarith [this])
          exact of_neg ln (h1.trans h2)
        · exact of_pos lp (mmin l (Finset.mem_filter.2 ⟨lO,lp⟩))
      have e:=only m mO Dm
      rw [e] at mσ
      linarith
    ·
      let N:=O.filter (fun l=>σ l<0)
      have hN : N.Nonempty := ⟨p,Finset.mem_filter.2 ⟨pO,pσ'⟩⟩
      obtain ⟨m,mN,mmax⟩:=N.exists_max_image τ hN
      obtain ⟨mO,mσ⟩:=Finset.mem_filter.1 mN
      have Dm : ∀ l∈O,σ l*(τ m-τ l)≤0 := by
        intro l lO
        rcases lt_or_gt_of_ne (ne l lO) with ln | lp
        · exact of_neg ln (mmax l (Finset.mem_filter.2 ⟨lO,ln⟩))
        · have h1 : τ m≤τ k := ge_of_neg mσ (Dk m mO)
          have h2 : τ k≤τ l := le_of_pos lp (Dk l lO)
          exact of_pos lp (h1.trans h2)
      have e:=only m mO Dm
      rw [e] at mσ
      linarith
  · intro side
    rw [Finset.card_eq_one]
    rcases side with pos | neg
    · obtain ⟨k,kO,kmin⟩:=O.exists_min_image τ hO
      refine ⟨k,Finset.ext fun m=>?_⟩
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨mO,Dm⟩
        have h1 : τ m≤τ k := le_of_pos (pos k kO) (Dm k kO)
        exact inj mO kO (le_antisymm h1 (kmin m mO))
      · rintro rfl
        exact ⟨kO,fun l lO=>of_pos (pos l lO) (kmin l lO)⟩
    · obtain ⟨k,kO,kmax⟩:=O.exists_max_image τ hO
      refine ⟨k,Finset.ext fun m=>?_⟩
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨mO,Dm⟩
        have h1 : τ k≤τ m := ge_of_neg (neg k kO) (Dm k kO)
        exact inj mO kO (le_antisymm (kmax m mO) h1)
      · rintro rfl
        exact ⟨kO,fun l lO=>of_neg (neg l lO) (kmax l lO)⟩

section Geometry
variable {L : Type*} [Fintype L] [DecidableEq L] {loc : L → Point}

def others (i j : L) : Finset L := (Finset.univ.erase i).erase j

theorem mem_others {i j k : L} : k∈others i j ↔ k≠i ∧ k≠j := by
  simp only [others,Finset.mem_erase,Finset.mem_univ,and_true]
  exact and_comm

noncomputable def side (loc : L → Point) (i j k : L) : ℝ := orient (loc i) (loc j) (loc k)

noncomputable def param (loc : L → Point) (i j k : L) : ℝ :=
  power (loc i) (loc j) (loc k)/side loc i j k

omit [Fintype L] [DecidableEq L] in
private theorem power_eq (loc : L → Point) (i j k : L) (h : side loc i j k≠0) :
    power (loc i) (loc j) (loc k)=param loc i j k*side loc i j k := by
  unfold param
  field_simp

theorem mem_iff (gen : Generic loc) {i j k : L} (ij : i≠j) (kO : k∈others i j) :
    ({i,j,k} : Finset L)∈labelledTriangles loc Finset.univ ↔
      ∀ l∈others i j,side loc i j l*(param loc i j k-param loc i j l)≤0 := by
  obtain ⟨ki,kj⟩:=mem_others.1 kO
  have hk : side loc i j k≠0 := gen.1 i j k ij (Ne.symm ki) (Ne.symm kj)
  have sq : 0<side loc i j k*side loc i j k := mul_self_pos.2 hk
  rw [mem_triangle loc Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) (Finset.mem_univ k) hk]
  have key (l : L) : Outside (loc i) (loc j) (loc k) (loc l) ↔
      side loc i j k*incircle (loc i) (loc j) (loc k) (loc l)≤0 :=
    outside_iff _ _ _ _ (w:=side loc i j k) sq
  constructor
  · intro face l lO
    obtain ⟨li,lj⟩:=mem_others.1 lO
    have hl : side loc i j l≠0 := gen.1 i j l ij (Ne.symm li) (Ne.symm lj)
    have o:=(key l).1 (face.2.2.2.2 (loc l) ⟨l,Finset.mem_coe.2 (Finset.mem_univ l),rfl⟩)
    rw [incircle_power,power_eq loc i j k hk,power_eq loc i j l hl] at o
    change side loc i j k*(param loc i j k*side loc i j k*side loc i j l-
      param loc i j l*side loc i j l*side loc i j k)≤0 at o
    have e : side loc i j k*(param loc i j k*side loc i j k*side loc i j l-
        param loc i j l*side loc i j l*side loc i j k)=
        (side loc i j k*side loc i j k)*(side loc i j l*(param loc i j k-param loc i j l)) := by ring
    rw [e] at o
    by_contra c
    exact (not_le.2 (mul_pos sq (lt_of_not_ge c))) o
  · intro D
    refine ⟨⟨i,Finset.mem_coe.2 (Finset.mem_univ i),rfl⟩,⟨j,Finset.mem_coe.2 (Finset.mem_univ j),rfl⟩,
      ⟨k,Finset.mem_coe.2 (Finset.mem_univ k),rfl⟩,hk,?_⟩
    rintro _ ⟨l,-,rfl⟩
    apply (key l).2
    by_cases li : l=i
    · subst li
      have z : incircle (loc l) (loc j) (loc k) (loc l)=0 := by unfold incircle orient;ring
      rw [z,mul_zero]
    by_cases lj : l=j
    · subst lj
      have z : incircle (loc i) (loc l) (loc k) (loc l)=0 := by unfold incircle orient;ring
      rw [z,mul_zero]
    have lO : l∈others i j := mem_others.2 ⟨li,lj⟩
    have hl : side loc i j l≠0 := gen.1 i j l ij (Ne.symm li) (Ne.symm lj)
    rw [incircle_power,power_eq loc i j k hk,power_eq loc i j l hl]
    change side loc i j k*(param loc i j k*side loc i j k*side loc i j l-
      param loc i j l*side loc i j l*side loc i j k)≤0
    have e : side loc i j k*(param loc i j k*side loc i j k*side loc i j l-
        param loc i j l*side loc i j l*side loc i j k)=
        (side loc i j k*side loc i j k)*(side loc i j l*(param loc i j k-param loc i j l)) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos sq.le (D l lO)

theorem param_injOn (gen : Generic loc) {i j : L} (ij : i≠j) :
    Set.InjOn (param loc i j) (others i j) := by
  intro k kO l lO e
  obtain ⟨ki,kj⟩:=mem_others.1 kO
  obtain ⟨li,lj⟩:=mem_others.1 lO
  by_contra kl
  have hk : side loc i j k≠0 := gen.1 i j k ij (Ne.symm ki) (Ne.symm kj)
  have hl : side loc i j l≠0 := gen.1 i j l ij (Ne.symm li) (Ne.symm lj)
  apply gen.2 i j k l ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl
  rw [incircle_power,power_eq loc i j k hk,power_eq loc i j l hl]
  change param loc i j k*side loc i j k*side loc i j l-param loc i j l*side loc i j l*side loc i j k=0
  rw [e]
  ring

theorem through_eq (gen : Generic loc) {i j : L} (ij : i≠j) :
    through loc i j=((others i j).filter (fun k=>
      ∀ l∈others i j,side loc i j l*(param loc i j k-param loc i j l)≤0)).image
      (fun k=>({i,j,k} : Finset L)) := by
  ext F
  rw [through,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨mem,iF,jF⟩
    have three : F.card=3 := by
      classical
      rw [labelledTriangles,Finset.mem_filter] at mem
      exact mem.2.1
    have two : ({i,j} : Finset L).card<F.card := by
      rw [three,Finset.card_pair ij]
      omega
    obtain ⟨k,kF,kij⟩:=Finset.exists_mem_notMem_of_card_lt_card two
    have ki : k≠i := fun h=>kij (by rw [h];exact Finset.mem_insert_self i _)
    have kj : k≠j := fun h=>kij (by rw [h];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have sub : ({i,j,k} : Finset L)⊆F := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact iF
      · exact jF
      · exact kF
    have card3 : ({i,j,k} : Finset L).card=3 := by
      rw [Finset.card_insert_of_notMem (by simp [ij,Ne.symm ki]),Finset.card_pair (Ne.symm kj)]
    have eq : ({i,j,k} : Finset L)=F := Finset.eq_of_subset_of_card_le sub (by rw [three,card3])
    have kO : k∈others i j := mem_others.2 ⟨ki,kj⟩
    refine ⟨k,Finset.mem_filter.2 ⟨kO,(mem_iff gen ij kO).1 (by rw [eq];exact mem)⟩,eq⟩
  · rintro ⟨k,kD,rfl⟩
    obtain ⟨kO,D⟩:=Finset.mem_filter.1 kD
    exact ⟨(mem_iff gen ij kO).2 D,Finset.mem_insert_self i _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩

theorem card_through (gen : Generic loc) {i j : L} (ij : i≠j) :
    (through loc i j).card=((others i j).filter (fun k=>
      ∀ l∈others i j,side loc i j l*(param loc i j k-param loc i j l)≤0)).card := by
  rw [through_eq gen ij]
  apply Finset.card_image_of_injOn
  intro k kD l lD e
  obtain ⟨ki,kj⟩:=mem_others.1 (Finset.mem_filter.1 kD).1
  have e' : ({i,j,k} : Finset L)={i,j,l} := e
  have : k∈({i,j,l} : Finset L) := by
    rw [←e']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  simp only [Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with h | h | h
  · exact absurd h ki
  · exact absurd h kj
  · exact h

theorem hull_edge_iff (gen : Generic loc) (three : 3≤Fintype.card L) {i j : L} (ij : i≠j) :
    (through loc i j).card=1 ↔ HullEdge loc i j := by
  rw [card_through gen ij]
  have hO : (others i j).Nonempty := by
    rw [←Finset.card_pos,others,Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm ij,Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    omega
  have ne : ∀ l∈others i j,side loc i j l≠0 := fun l lO=>
    gen.1 i j l ij (Ne.symm (mem_others.1 lO).1) (Ne.symm (mem_others.1 lO).2)
  refine (one_iff (others i j) hO (side loc i j) (param loc i j) ne (param_injOn gen ij)).trans ?_
  unfold HullEdge side
  constructor
  · rintro (h | h)
    · exact Or.inl fun k ki kj=>h k (mem_others.2 ⟨ki,kj⟩)
    · exact Or.inr fun k ki kj=>h k (mem_others.2 ⟨ki,kj⟩)
  · rintro (h | h)
    · exact Or.inl fun k kO=>h k (mem_others.1 kO).1 (mem_others.1 kO).2
    · exact Or.inr fun k kO=>h k (mem_others.1 kO).1 (mem_others.1 kO).2

theorem hull_determined {loc' : L → Point} (gen : Generic loc) (gen' : Generic loc')
    (three : 3≤Fintype.card L) (same : labelledTriangles loc Finset.univ=labelledTriangles loc' Finset.univ)
    {i j : L} (ij : i≠j) : HullEdge loc i j ↔ HullEdge loc' i j := by
  rw [←hull_edge_iff gen three ij,←hull_edge_iff gen' three ij]
  unfold through
  rw [same]

end Geometry

theorem observed_hull_edge_iff {n : ℕ} (y : Fin n → GridCurves.Point) (x : Fin n → ℂ)
    (gen : Generic (fun i=>(((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)))
    (three : 3≤n) {i j : Fin n} (ij : i≠j) :
    ((Reduction.observed y x).filter (fun F=>i∈F ∧ j∈F)).card=1 ↔
      HullEdge (fun i=>(((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)) i j :=
  hull_edge_iff gen (by rw [Fintype.card_fin];exact three) ij

end MostLikelyDelaunay.ComplementsHullEdges
