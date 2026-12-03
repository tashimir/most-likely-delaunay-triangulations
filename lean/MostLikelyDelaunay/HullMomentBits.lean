-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullQuadraticMoments
import MostLikelyDelaunay.PlacementCostExpr

namespace MostLikelyDelaunay.HullMomentBits
open PlacementCostExpr RationalClearance RationalClearanceBits HullQuadraticMoments HullCubature

abbrev Entry := (Fin 5→ℕ) × ℚ

private def powExpr (a : ℚ) : ℕ → Expr
  | 0=>.atom 1
  | n+1=>.binary .times (powExpr a n) (.atom a)

private def denominator (n : ℕ) (a : Expr) := Expr.binary .divide a (.atom (n+1:ℕ))

def item (odd : Bool) (D : ℚ) (t : Entry) : Expr :=
  if t.1 0%2=(if odd then 1 else 0) then
    denominator (t.1 4) (denominator (t.1 3) (denominator (t.1 2)
      (denominator (t.1 1) (.binary .times (.atom t.2) (powExpr D (t.1 0/2))))))
  else .atom 0

def table (odd : Bool) (D : ℚ) : List Entry → Expr
  | []=>.atom 0
  | t::ts=>.binary .plus (item odd D t) (table odd D ts)

private theorem pow_spec (a : ℚ) (n : ℕ) :
    val (powExpr a n)=a^n ∧ nodes (powExpr a n)=2*n+1 := by
  induction n with
  | zero=>simp [val,nodes,powExpr]
  | succ n ih=>simp [val,nodes,powExpr,ih,pow_succ,Op.value];omega

private theorem item_eq (p : Poly) (D : ℚ) (e : Index) (odd : Bool) :
    val (item odd D (fun i=>e i,p.coeff e))=
      (if odd then oddPart D p e else evenPart D p e) := by
  cases odd <;> simp [item,denominator,evenPart,oddPart,term,moment,Fin.prod_univ_succ]
    <;> split_ifs <;> simp [val,Op.value,pow_spec,div_eq_mul_inv] <;> ring

private theorem tables (odd : Bool) (D : ℚ) (p : Poly) (ts : List Index) :
    val (table odd D (ts.map fun e=>(fun i=>e i,p.coeff e)))=
      (ts.map (fun e=>if odd then oddPart D p e else evenPart D p e)).sum := by
  induction ts with
  | nil=>simp [table,val]
  | cons t ts ih=>simp [table,val,Op.value,ih,item_eq]

theorem both_components (p : Poly) (D : ℚ) :
    let ts:=p.support.toList.map (fun e=>(fun i=>e i,p.coeff e))
    (val (table false D ts),val (table true D ts))=reduce D p := by
  simp [tables,reduce]

private theorem atom_nat {n b : ℕ} (h : n≤2^b) : bounded (n:ℚ) b := by
  simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff]
    using And.intro h (Nat.one_le_pow b 2 (by decide))

private theorem pow_leaves (a : ℚ) (n b : ℕ) (h : bounded a b) : boundedLeaves b (powExpr a n) := by
  induction n with
  | zero=>exact atom_nat (Nat.one_le_pow b 2 (by decide))
  | succ n ih=>exact ⟨ih,h⟩

private theorem item_bounds (odd : Bool) (D : ℚ) (t : Entry) {b L : ℕ} (hD : bounded D b)
    (fits : L+1≤2^b) (hc : bounded t.2 b) (he : ∀i,t.1 i≤L) :
    nodes (item odd D t)≤2*L+11 ∧ boundedLeaves b (item odd D t) := by
  unfold item
  by_cases h:t.1 0%2=(if odd then 1 else 0)
  · simp only [h,ite_true]
    constructor
    · simp [denominator,nodes,(pow_spec ..).2];have h:=he 0;omega
    · have v (i : Fin 5) : bounded ((t.1 i+1:ℕ):ℚ) b := atom_nat (by have h:=he i;omega)
      exact ⟨⟨⟨⟨⟨hc,pow_leaves _ _ _ hD⟩,v 1⟩,v 2⟩,v 3⟩,v 4⟩
  · simp only [h,ite_false]
    exact ⟨by dsimp [nodes];omega,atom_nat (Nat.zero_le _)⟩

private theorem table_bounds (odd : Bool) (D : ℚ) (ts : List Entry) {b L : ℕ} (hD : bounded D b)
    (fits : L+1≤2^b) (hc : ∀t∈ts,bounded t.2 b ∧ ∀i,t.1 i≤L) :
    nodes (table odd D ts)≤1+ts.length*(2*L+12) ∧ boundedLeaves b (table odd D ts) := by
  induction ts with
  | nil=>exact ⟨by simp [table,nodes],atom_nat (Nat.zero_le _)⟩
  | cons t ts ih=>
    obtain ⟨a,sa⟩:=item_bounds odd D t hD fits (hc t (by simp)).1 (hc t (by simp)).2
    obtain ⟨c,sc⟩:=ih (fun t ht=>hc t (by simp [ht]))
    exact ⟨by simp only [table,nodes,List.length_cons,Nat.add_mul,Nat.one_mul];omega,⟨sa,sc⟩⟩

theorem component_work (odd : Bool) (p : Poly) (D : ℚ) {b : ℕ} (hD : bounded D b)
    (fits : p.totalDegree+1≤2^b) (hc : ∀e∈p.support,bounded (p.coeff e) b) :
    let L:=p.totalDegree
    let J:=1+(L+1)^5*(2*L+12)
    let ts:=p.support.toList.map (fun e=>(fun i=>e i,p.coeff e))
    work (table odd D ts)≤J*tick (J*(b+1)+1) ∧ bounded (val (table odd D ts)) (J*(b+1)) := by
  dsimp only
  let ts:=p.support.toList.map (fun e=>(fun i=>e i,p.coeff e))
  have good : ∀ t∈ts,bounded t.2 b ∧ ∀i,t.1 i≤p.totalDegree := by
    rintro t ht
    rcases List.mem_map.mp ht with ⟨e,he,rfl⟩
    have h:=Finset.mem_toList.mp he
    exact ⟨hc _ h,fun i=>(MvPolynomial.le_degreeOf_of_mem_support i h).trans
      (MvPolynomial.degreeOf_le_totalDegree p i)⟩
  obtain ⟨a,c⟩:=table_bounds odd D ts hD fits good
  have length : ts.length≤(p.totalDegree+1)^5 := by simpa [ts] using HullQuadraticMoments.table_size p
  have size:=a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ length) 1)
  obtain ⟨bound,wk⟩:=safe _ c
  refine ⟨wk.trans (Nat.mul_le_mul size (tick_mono (by gcongr))),bound.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  gcongr

end MostLikelyDelaunay.HullMomentBits
