-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GeometryMarkedProgram
import MostLikelyDelaunay.DecoderOracle
import MostLikelyDelaunay.GridSparseLabelBits

namespace MostLikelyDelaunay.DictPrimitives
open FaceCost FaceCost.Code GridCurves CellRealization DecoderProgram DecoderBits
open GeometryLabels CycleRecordCost

scoped instance : Width ℕ := ⟨fun x=>x.bits.length⟩
scoped instance : Width Quartet := ⟨fun q=>width (q 0)+width (q 1)+width (q 2)+width (q 3)+4⟩
scoped instance : Width DecoderProgram.Row := ⟨fun r=>width (r.name,r.marked,r.cycle)⟩
scoped instance : Width DecoderProgram.Block := ⟨fun b=>width (b.rows,b.bridges)⟩

def packRow : Code (ℕ × Quartet × List Quartet) DecoderProgram.Row :=
  ⟨fun r=>⟨r.1,r.2.1,r.2.2⟩,width,.times (.k 2) .var,fun x=>by change width x+width x≤2*width x; omega⟩
def packBlock : Code (List DecoderProgram.Row × List Quartet) DecoderProgram.Block :=
  ⟨fun b=>⟨b.1,b.2⟩,width,.times (.k 2) .var,fun x=>by change width x+width x≤2*width x; omega⟩

def zipC [Width α] [Width β] : Code (List α × List β) (List (α×β)) where
  val x:=x.1.zip x.2
  cost x:=4*width x+2
  cap:=.plus (.times (.k 5) .var) (.k 2)
  valid x:=by
    obtain ⟨a,b⟩:=x
    have le (s : List α) (t : List β) : width (s.zip t)≤width s+width t+1 := by
      induction s generalizing t with
      | nil => change 1≤_;omega
      | cons x xs ih =>
        cases t with
        | nil => change 1≤_;omega
        | cons y ys =>
          have:=ih ys
          change width x+width y+1+1+width (xs.zip ys) ≤ width x+1+width xs+(width y+1+width ys)+1
          omega
    have:=le a b
    change width (a.zip b)+(4*(width a+width b+1)+2)≤5*(width a+width b+1)+2
    omega

theorem zip_fn (f : Fin n→α) (g : Fin n→β) :
    (List.ofFn f).zip (List.ofFn g)=List.ofFn (fun i=>(f i,g i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ (f:=f),List.ofFn_succ (f:=g),List.ofFn_succ (f:=fun i=>(f i,g i))];simp [ih]

def pointEq : Code (Point × Point) Bool :=
  boolAnd (eqQ (left fstC) (left sndC)) (eqQ (right fstC) (right sndC))

theorem pointEq_val (x y : Point) : pointEq.val (x,y)=decide (x=y) := by
  change (decide (x.1=y.1) && decide (x.2=y.2))=decide (x=y)
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩;by_cases h : a=c <;> by_cases k : b=d <;> simp [h,k]

theorem bits_bound (v : ℕ) : v.bits.length≤v := by
  induction v using Nat.binaryRec' with
  | zero => decide
  | bit b n pos ih =>
    rw [Nat.bits_append_bit n b pos,List.length_cons]
    cases b <;> simp [Nat.bit] at * <;> omega

def indexC : Code (List Point × Point) ℕ where
  val x:=x.1.idxOf x.2
  cost x:=(x.1.length+1)*(pointEq.cap.atN (width x)+6*(width x+2))
  cap:=let g:=P.plus .var (.k 2)
       .plus g (.times g (.plus pointEq.cap (.times (.k 6) g)))
  valid x:=by
    have h:=List.idxOf_le_length (l:=x.1) (a:=x.2)
    have len:=length_le_width x.1
    have wid : width (x.1.idxOf x.2)≤width x+2 := by
      change (x.1.idxOf x.2).bits.length≤_
      have := bits_bound (x.1.idxOf x.2)
      change _ ≤ width x.1+width x.2+1+2;omega
    apply Nat.add_le_add wid
    apply Nat.mul_le_mul_right
    change x.1.length+1≤width x.1+width x.2+1+2
    omega

def siteC (i : Fin 4) : Code Cell Point :=
  compose (⟨fun ps=>ps[i.val]?.getD (0,0),fun ps=>width ps+3,
    .plus (.times (.k 2) .var) (.k (width ((0,0):Point)+3)),fun ps=>by
      have le : width (ps[i.val]?.getD ((0,0):Point))≤width ps+width ((0,0):Point) := by
        by_cases h : i.val<ps.length
        · rw [List.getElem?_eq_getElem h,Option.getD_some];exact (width_le_of_mem (List.getElem_mem ..)).trans (Nat.le_add_right ..)
        · rw [List.getElem?_eq_none (show ps.length ≤ i.val by omega)];exact Nat.le_add_left ..
      change _+(width ps+3)≤2*width ps+(width ((0,0):Point)+3); omega⟩ : Code (List Point) Point)
    CellRealizationCost.fourC

theorem siteC_val (c : Cell) (i : Fin 4) : (siteC i).val c=site c i := by
  change ((CellRealizationCost.fourC.val c)[i.val]?).getD _=_
  rw [CellRealizationCost.fourC_value,List.getElem?_eq_getElem (by simp [vertices,localSites])]
  rfl

def tab4 : Code ((ℕ×ℕ)×(ℕ×ℕ)) Quartet where
  val x:=![x.1.1,x.1.2,x.2.1,x.2.2]
  cost:=width
  cap:=.plus (.times (.k 2) .var) (.k 4)
  valid x:=by
    change width x.1.1+width x.1.2+width x.2.1+width x.2.2+4+width x≤2*width x+4
    have e:width x=width x.1.1+width x.1.2+1+(width x.2.1+width x.2.2+1)+1:=rfl
    omega

def quartetC : Code (List Point × Cell) Quartet :=
  let a (i : Fin 4) := compose indexC (pair fstC (compose (siteC i) sndC))
  compose tab4 (pair (pair (a 0) (a 1)) (pair (a 2) (a 3)))

theorem quartet_val (xs : List Point) (c : Cell) (i : Fin 4) : quartetC.val (xs,c) i=xs.idxOf (site c i) := by
  fin_cases i <;> change xs.idxOf ((siteC _).val c)=_ <;> rw [siteC_val] <;> rfl

end MostLikelyDelaunay.DictPrimitives
