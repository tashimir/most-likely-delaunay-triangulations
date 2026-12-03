-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullOracle

namespace MostLikelyDelaunay.HullExecutable
open HullOracle HullQuadraticMoments HullEdgePolynomial
open MvPolynomial

private def idx (f : Fin 5→ℕ) : Index where
  toFun:=f
  support:=Finset.univ.filter fun i=>f i≠0
  mem_support_toFun:=by simp

private def read (k : Index) (xs : Multiset (Index×ℚ)) : ℚ :=
  (xs.map fun p=>if k=p.1 then p.2 else 0).sum

private theorem read_map (s : Finset Index) (f : Index→ℚ) (k : Index) :
    read k (s.val.map fun i=>(i,f i))=if k∈s then f k else 0 := by
  rw [read,Multiset.map_map]
  exact Finset.sum_ite_eq s k f

private def memo (s : Finset Index) (f : Index→ℚ) : Poly :=
  let xs:=s.val.map fun i=>(i,f i)
  AddMonoidAlgebra.ofCoeff {
    support:=s.filter fun i=>f i≠0
    toFun:=fun i=>read i xs
    mem_support_toFun:=by intro i;simp [xs,read_map]}

private theorem memo_coeff (s : Finset Index) (f : Index→ℚ) (i : Index) :
    (memo s f).coeff i=if i∈s then f i else 0 := by
  change read i (s.val.map fun k=>(k,f k))=_
  simp [read_map]

private def atom (i : Index) (c : ℚ) : Poly := memo {i} (fun _=>c)

private theorem atom_eq (i : Index) (c : ℚ) : atom i c=MvPolynomial.monomial i c := by
  ext j
  simp [atom,memo_coeff,coeff_monomial,eq_comm]

private def constP (c : ℚ) := atom (idx fun _=>0) c
private def varP (i : Fin 5) := atom (idx fun j=>if i=j then 1 else 0) 1

private theorem const_eq (c : ℚ) : constP c=C c := by rw [constP,atom_eq];rfl
private theorem var_eq (i : Fin 5) : varP i=X i := by
  rw [varP,atom_eq,X]
  have h : idx (fun j=>if i=j then 1 else 0)=Finsupp.single i 1 := by
    apply Finsupp.ext;intro j;exact (Finsupp.single_apply).symm
  rw [h]

private def addP (a b : Poly) : Poly := memo (a.support∪b.support) (fun i=>a.coeff i+b.coeff i)

private theorem add_eq (a b : Poly) : addP a b=a+b := by
  ext i
  rw [addP,memo_coeff]
  change (if i∈_ then _ else _) = a.coeff i + b.coeff i
  split_ifs with h
  · rfl
  · have h' := not_or.mp (fun k=>h (Finset.mem_union.mpr k))
    simp [notMem_support_iff.mp h'.1,notMem_support_iff.mp h'.2]

private def keyPlus (a b : Index) := idx fun i=>a i+b i
private def keyMinus (a b : Index) := idx fun i=>a i-b i

private theorem plus_eq (a b : Index) : keyPlus a b=a+b := by ext;rfl
private theorem minus_eq (a b : Index) : keyMinus a b=a-b := by ext;rfl

private def product (a b : Poly) : Poly :=
  memo (a.support.biUnion fun i=>b.support.image (keyPlus i))
    (fun e=>∑ f∈b.support,if ∀i:Fin 5,f i≤e i then a.coeff (keyMinus e f)*b.coeff f else 0)

private theorem product_eq (a b : Poly) : product a b=a*b := by
  ext e
  rw [product,memo_coeff]
  split_ifs with h
  · conv_rhs=>rw [b.as_sum]
    simp only [Finset.mul_sum,coeff_sum,coeff_mul_monomial',minus_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finsupp.le_def]
  · symm;apply notMem_support_iff.mp
    intro bad
    obtain ⟨i,hi,j,hj,sum⟩:=Finset.mem_add.mp (support_mul a b bad)
    exact h (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,hj,(plus_eq i j).trans sum⟩⟩)

private def run : Expression → Poly
  | .c z=>constP z
  | .var i=>varP i
  | .add a b=>addP (run a) (run b)
  | .mul a b=>product (run a) (run b)

private theorem run_eq (a : Expression) : run a=a.poly := by
  induction a with
  | c x=>exact const_eq _
  | var i=>exact var_eq _
  | add a b ha hb=>simp [run,Expression.poly,add_eq,ha,hb]
  | mul a b ha hb=>simp [run,Expression.poly,product_eq,ha,hb]

private def series (a : Poly) : ℕ→Poly×Poly
  | 0=>(constP 1,constP 1)
  | k+1=>
    let v:=series a k
    let w:=product v.1 a
    (w,addP v.2 (product (constP (((k+1).factorial:ℚ)⁻¹)) w))

private theorem series_eq (a : Poly) (k : ℕ) : series a k=(a^k,taylor a k) := by
  induction k with
  | zero=>simp [series,const_eq,taylor]
  | succ k h=>simp [series,h,product_eq,add_eq,const_eq,taylor,Finset.sum_range_succ,pow_succ]

def capValue (e : Edge) (n U q : ℕ) : ℚ :=
  let j:=stable_precision q
  let R:=HullCapTail.radius (j+2)
  let k:=TaylorBounds.degree (HullCapIntegral.budget U R (j+2))
  let p:=product (run (pre e R)) (series (run (arg e R)) k).2
  let A:=∑ t∈p.support,evenPart (D e) p t
  let B:=∑ t∈p.support,oddPart (D e) p t
  HullMomentRounding.value A B n j (word A B n)/NormalSampler.evaluator (2^j) e.shift

theorem correct (e : Edge) (n U q : ℕ) : capValue e n U q=approximate e n U q := by
  simp only [capValue,approximate,product_eq,series_eq,run_eq,approximation,reduce]

end MostLikelyDelaunay.HullExecutable
