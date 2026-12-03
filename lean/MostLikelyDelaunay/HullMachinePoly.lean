-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullExecutable

namespace MostLikelyDelaunay.HullMachinePoly
open HullQuadraticMoments HullCubature HullEdgePolynomial MvPolynomial
open scoped BigOperators

abbrev Key := ℕ×ℕ×ℕ×ℕ×ℕ
abbrev LPoly := List (Key×ℚ)

def expo (k : Key) : Fin 5 → ℕ := ![k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2]

noncomputable def idx (k : Key) : Index := Finsupp.equivFunOnFinite.symm (expo k)

theorem idx_apply (k : Key) (i : Fin 5) : idx k i=expo k i := by
  simp [idx]

def keyOf (e : Index) : Key := (e 0,e 1,e 2,e 3,e 4)

theorem idx_keyOf (e : Index) : idx (keyOf e)=e := by
  ext i
  rw [idx_apply]
  fin_cases i <;> rfl

theorem keyOf_idx (k : Key) : keyOf (idx k)=k := by
  simp only [keyOf,idx_apply]
  rfl

theorem idx_injective : Function.Injective idx := fun k l h=>by
  rw [←keyOf_idx k,←keyOf_idx l,h]

def addK (k l : Key) : Key :=
  (k.1+l.1,k.2.1+l.2.1,k.2.2.1+l.2.2.1,k.2.2.2.1+l.2.2.2.1,k.2.2.2.2+l.2.2.2.2)

theorem idx_add (k l : Key) : idx (addK k l)=idx k+idx l := by
  ext i
  rw [Finsupp.add_apply,idx_apply,idx_apply,idx_apply]
  fin_cases i <;> rfl

noncomputable def toPoly (l : LPoly) : Poly := (l.map fun t=>monomial (idx t.1) t.2).sum

@[simp] theorem toPoly_nil : toPoly []=0 := rfl

@[simp] theorem toPoly_cons (t : Key×ℚ) (l : LPoly) :
    toPoly (t::l)=monomial (idx t.1) t.2+toPoly l := by
  simp [toPoly]

theorem toPoly_append (l r : LPoly) : toPoly (l++r)=toPoly l+toPoly r := by
  simp [toPoly]

theorem coeff_toPoly (l : LPoly) (e : Index) :
    (toPoly l).coeff e=(l.map fun t=>if idx t.1=e then t.2 else 0).sum := by
  induction l with
  | nil=>simp
  | cons t l ih=>simp [ih,coeff_monomial]

def prodL (p q : LPoly) : LPoly := p.flatMap fun s=>q.map fun t=>(addK s.1 t.1,s.2*t.2)

private theorem toPoly_row (s : Key×ℚ) (q : LPoly) :
    toPoly (q.map fun t=>(addK s.1 t.1,s.2*t.2))=monomial (idx s.1) s.2*toPoly q := by
  induction q with
  | nil=>simp
  | cons t q ih=>simp only [List.map_cons,toPoly_cons,ih,mul_add,monomial_mul_monomial,idx_add]

theorem toPoly_prodL (p q : LPoly) : toPoly (prodL p q)=toPoly p*toPoly q := by
  induction p with
  | nil=>simp [prodL]
  | cons s p ih=>
    have e : prodL (s::p) q=(q.map fun t=>(addK s.1 t.1,s.2*t.2))++prodL p q := by
      simp [prodL]
    rw [e,toPoly_append,toPoly_row,ih,toPoly_cons,add_mul]

def mulEntry (p q : LPoly) (e : Key) : ℚ := ((prodL p q).map fun t=>if t.1=e then t.2 else 0).sum

theorem mulEntry_eq (p q : LPoly) (e : Key) : mulEntry p q e=(toPoly p*toPoly q).coeff (idx e) := by
  rw [←toPoly_prodL,coeff_toPoly,mulEntry]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [idx_injective.eq_iff]

def mulL (ks : List Key) (p q : LPoly) : LPoly := ks.map fun e=>(e,mulEntry p q e)

noncomputable def dense (ks : List Key) (P : Poly) : LPoly := ks.map fun k=>(k,P.coeff (idx k))

theorem mulL_dense (ks : List Key) (p q : LPoly) : mulL ks p q=dense ks (toPoly p*toPoly q) := by
  apply List.map_congr_left
  intro e _
  rw [mulEntry_eq]

def Covers (ks : List Key) (P : Poly) : Prop := ∀ e∈P.support,∃ k∈ks,idx k=e

theorem toPoly_dense {ks : List Key} (hk : ks.Nodup) {P : Poly} (cover : Covers ks P) :
    toPoly (dense ks P)=P := by
  classical
  ext e
  rw [coeff_toPoly]
  simp only [dense,List.map_map,Function.comp_def]
  by_cases h : ∃ k∈ks,idx k=e
  · obtain ⟨k0,mem,rfl⟩:=h
    rw [←List.sum_toFinset _ hk]
    have same (k : Key) : (if idx k=idx k0 then P.coeff (idx k) else 0)=
        if k0=k then P.coeff (idx k0) else 0 := by
      by_cases hk' : k0=k
      · subst hk';simp
      · have ne : ¬idx k=idx k0 := fun e=>hk' (idx_injective e).symm
        simp only [ne,hk',↓reduceIte]
    simp only [same]
    rw [Finset.sum_ite_eq]
    simp [mem]
  · have zero : P.coeff e=0 := by
      by_contra nz
      exact h (cover e (mem_support_iff.mpr nz))
    rw [zero]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp hx
    have ne : ¬idx k=e := fun e'=>h ⟨k,mk,e'⟩
    simp only [ne,↓reduceIte]

def box (D : ℕ) : List Key :=
  let r:=List.range (D+1)
  r ×ˢ (r ×ˢ (r ×ˢ (r ×ˢ r)))

theorem box_nodup (D : ℕ) : (box D).Nodup := by
  have r:=List.nodup_range (n:=D+1)
  exact r.product (r.product (r.product (r.product r)))

theorem mem_box {D : ℕ} {k : Key} :
    k∈box D ↔ k.1≤D ∧ k.2.1≤D ∧ k.2.2.1≤D ∧ k.2.2.2.1≤D ∧ k.2.2.2.2≤D := by
  obtain ⟨a,b,c,d,e⟩:=k
  simp [box,List.mem_product]

theorem covers_box {D : ℕ} {P : Poly} (deg : P.totalDegree≤D) : Covers (box D) P := by
  intro e he
  have b (i : Fin 5) : e i≤D :=
    (MvPolynomial.le_degreeOf_of_mem_support i he).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans deg)
  exact ⟨keyOf e,mem_box.mpr ⟨b 0,b 1,b 2,b 3,b 4⟩,idx_keyOf e⟩

def unitKey (i : Fin 5) : Key :=
  (if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,if i=3 then 1 else 0,
    if i=4 then 1 else 0)

theorem idx_unit (i : Fin 5) : idx (unitKey i)=Finsupp.single i 1 := by
  ext j
  rw [idx_apply,Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem idx_zero : idx (0,0,0,0,0)=0 := by
  ext j
  rw [idx_apply]
  fin_cases j <;> rfl

def exprL : Expression → LPoly
  | .c q=>[((0,0,0,0,0),q)]
  | .var i=>[(unitKey i,1)]
  | .add a b=>exprL a++exprL b
  | .mul a b=>prodL (exprL a) (exprL b)

theorem toPoly_exprL (x : Expression) : toPoly (exprL x)=x.poly := by
  induction x with
  | c q=>
    simp only [exprL,Expression.poly,toPoly_cons,toPoly_nil,add_zero,idx_zero]
    exact MvPolynomial.C_apply.symm
  | var i=>
    simp only [exprL,Expression.poly,toPoly_cons,toPoly_nil,add_zero,idx_unit]
    rfl
  | add a b ha hb=>simp [exprL,Expression.poly,toPoly_append,ha,hb]
  | mul a b ha hb=>simp [exprL,Expression.poly,toPoly_prodL,ha,hb]

def evenW (D : ℚ) (k : Key) : ℚ :=
  if k.1%2=0 then
    1/((k.2.1:ℚ)+1)*(1/((k.2.2.1:ℚ)+1)*(1/((k.2.2.2.1:ℚ)+1)*(1/((k.2.2.2.2:ℚ)+1))))*D^(k.1/2)
  else 0

def oddW (D : ℚ) (k : Key) : ℚ :=
  if k.1%2=1 then
    1/((k.2.1:ℚ)+1)*(1/((k.2.2.1:ℚ)+1)*(1/((k.2.2.2.1:ℚ)+1)*(1/((k.2.2.2.2:ℚ)+1))))*D^(k.1/2)
  else 0

private theorem prod4 (e : Index) :
    ∏ i : Fin 4,(1:ℚ)/((e i.succ:ℚ)+1)=
      1/((e 1:ℚ)+1)*(1/((e 2:ℚ)+1)*(1/((e 3:ℚ)+1)*(1/((e 4:ℚ)+1)))) := by
  rw [Fin.prod_univ_four]
  simp only [mul_assoc]
  rfl

theorem evenPart_eq (D : ℚ) (P : Poly) (e : Index) : evenPart D P e=P.coeff e*evenW D (keyOf e) := by
  by_cases h : e 0%2=0
  · have h' : (keyOf e).1%2=0 := h
    simp only [evenPart,evenW,h,h',↓reduceIte,moment,term,prod4]
    simp only [keyOf]
    ring
  · have h' : ¬(keyOf e).1%2=0 := h
    simp only [evenPart,evenW,h,h',↓reduceIte,mul_zero]

theorem oddPart_eq (D : ℚ) (P : Poly) (e : Index) : oddPart D P e=P.coeff e*oddW D (keyOf e) := by
  by_cases h : e 0%2=1
  · have h' : (keyOf e).1%2=1 := h
    simp only [oddPart,oddW,h,h',↓reduceIte,moment,term,prod4]
    simp only [keyOf]
    ring
  · have h' : ¬(keyOf e).1%2=1 := h
    simp only [oddPart,oddW,h,h',↓reduceIte,mul_zero]

private theorem swap (l : LPoly) (ψ : Index → ℚ) (S : Finset Index) (hS : ∀ t∈l,idx t.1∈S) :
    ∑ e∈S,(l.map fun t=>if idx t.1=e then t.2 else 0).sum*ψ e=(l.map fun t=>t.2*ψ (idx t.1)).sum := by
  induction l with
  | nil=>simp
  | cons t l ih=>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    rw [ih (fun u hu=>hS u (List.mem_cons_of_mem _ hu))]
    congr 1
    simp only [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hS t List.mem_cons_self]

private theorem functional (l : LPoly) (ψ : Index → ℚ) :
    ∑ e∈(toPoly l).support,(toPoly l).coeff e*ψ e=(l.map fun t=>t.2*ψ (idx t.1)).sum := by
  classical
  let S:=(toPoly l).support∪(l.map fun t=>idx t.1).toFinset
  have sub : (toPoly l).support⊆S := Finset.subset_union_left
  rw [Finset.sum_subset sub (fun e _ he=>by rw [notMem_support_iff.mp he,zero_mul])]
  simp only [coeff_toPoly]
  apply swap l ψ S
  intro t ht
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))

theorem reduce_toPoly (D : ℚ) (l : LPoly) :
    reduce D (toPoly l)=((l.map fun t=>t.2*evenW D t.1).sum,(l.map fun t=>t.2*oddW D t.1).sum) := by
  simp only [reduce,evenPart_eq,oddPart_eq]
  rw [functional l (fun e=>evenW D (keyOf e)),functional l (fun e=>oddW D (keyOf e))]
  simp only [keyOf_idx]

end MostLikelyDelaunay.HullMachinePoly
