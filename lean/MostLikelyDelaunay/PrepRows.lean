-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.GeomTable
import MostLikelyDelaunay.Cells
import MostLikelyDelaunay.DictPrimitives
import MostLikelyDelaunay.PolynomialBounds

namespace MostLikelyDelaunay.PrepRows
open FaceCost FaceCost.Code GridCurves CellsTranslate GeomTable BitArithmeticWords
open GridEdgeListProducer GridSparseLabelBits SingleConstruction PolynomialBounds

def repeatRows [Width α] (xs : List α) : ℕ→Meter (List α)
  | 0=>⟨[],1⟩
  | r+1=>let z:=repeatRows xs r
         ⟨xs++z.val,z.cost+3*(width xs+1)⟩

theorem repeated [Width α] (xs : List α) (r : ℕ) :
    (repeatRows xs r).val=copies xs r := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [repeatRows,copies,ih]

private theorem append_width [Width α] (xs ys : List α) : width (xs++ys)+1=width xs+width ys := by
  induction xs with
  | nil=>change width ys+1=1+width ys;omega
  | cons x xs ih=>change width x+1+width (xs++ys)+1=width x+1+width xs+width ys;omega

theorem duplication [Width α] (xs : List α) (r : ℕ) :
    width (repeatRows xs r).val+(repeatRows xs r).cost≤2+4*r*(width xs+1) := by
  induction r with
  | zero=>simp [repeatRows,width,listWidth]
  | succ r ih=>
    have f:=append_width xs (repeatRows xs r).val
    change width (xs++(repeatRows xs r).val)+((repeatRows xs r).cost+3*(width xs+1))≤_
    rw [show 4*(r+1)*(width xs+1)=4*r*(width xs+1)+4*(width xs+1) by ring]
    omega

def pairs : Code (List Tagged) (List Row) := mapWith idC (right sndC)

def ordinals : Code (List Row) (List ℚ) where
  val xs:=(List.finRange xs.length).map (fun i=>(i.val:ℚ))
  cost xs:=8*(xs.length+1)*(width xs+4)
  cap:=let g:=P.plus .var (.k 4); .plus (.times (.k 10) (.times g g)) (.k 2)
  valid xs:=by
    have len:=length_le_width xs
    have entries (q : ℚ) (hq : q∈(List.finRange xs.length).map (fun i=>(i.val:ℚ))) : width q≤width xs+2 := by
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hq
      have b:=Nat.log2_le_self (RationalClearance.height (i.val:ℚ))
      simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast] at b
      change (RationalClearance.height (i.val:ℚ)).log2+1≤_
      simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
      have:=i.isLt;omega
    have out:=listWidth_bound _ _ entries
    simp only [List.length_map,List.length_finRange] at out
    have q1:=Nat.mul_le_mul (show xs.length≤width xs+4 by omega) (show width xs+2+1≤width xs+4 by omega)
    have q2:=Nat.mul_le_mul (show xs.length+1≤width xs+4 by omega) (le_refl (width xs+4))
    change _+8*(xs.length+1)*(width xs+4)≤10*((width xs+4)*(width xs+4))+2
    rw [Nat.mul_assoc];omega

def tagRows : Code (List Row) (List Tagged) := compose DictPrimitives.zipC (pair ordinals idC)

private def physical (raw : List Arc) (q : Enumerated.Entry) : Row :=
  (baseSites raw (scale q.1) (scale q.2.1),baseCentres raw (scale q.1) (scale q.2.1))

private theorem untagged (raw : List Arc) (cap : ℕ) :
    pairs.val (tagged (Enumerated.p raw cap) (Enumerated.c raw cap)) =
      (Enumerated.table cap).map (physical raw) := by
  change ((List.finRange _).map _).map Prod.snd=_
  rw [List.map_map,←List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h j
    simp only [List.getElem_ofFn,List.getElem_map]
    rfl

private theorem retagged (raw : List Arc) (code : ℕ) :
    tagRows.val ((table code).map (physical raw))=tagged (p raw code) (c raw code) := by
  let xs:=table code
  let ps:=fun i : Fin xs.length => physical raw (xs.get i)
  have val : xs.map (physical raw)=List.ofFn ps := by
    apply List.ext_getElem <;> simp [ps]
  change ((List.finRange (xs.map _).length).map (fun i=>(i.val:ℚ))).zip (xs.map (physical raw))=_
  rw [val]
  simp only [List.length_ofFn,←List.ofFn_eq_map,DictPrimitives.zip_fn,tagged]
  rfl

open scoped CounterTable in
def base (raw : List Arc) (b : ℕ) : Meter (List Tagged) :=
  let entries:=CounterTable.entries.val b
  let q:=CellsRows.batch raw b entries
  ⟨q.val,q.cost+CounterTable.entries.cost b⟩

theorem base_value (raw : List Arc) (b : ℕ) :
    (base raw b).val=tagged (Enumerated.p raw b) (Enumerated.c raw b) := by
  dsimp only [base]
  rw [CounterTable.entries_value,CellsRows.batch_exact]

open scoped CounterTable in
theorem base_poly : ∃ H : FaceCost.P,∀ raw : List Arc,∀ b : ℕ, Degree raw → Simple raw → Planar raw →
    width (base raw b).val+(base raw b).cost≤H.atN (inputBits raw+b) := by
  obtain ⟨P,work⟩:=CellsRows.polynomial
  refine ⟨.plus P (.comp CounterTable.entries.cap (.plus .var (.k 1))),fun raw b d s p=>?_⟩
  dsimp only [base]
  rw [CounterTable.entries_value]
  have h:=work raw b d s p
  have k:=CounterTable.entries.valid b
  have mono:=CounterTable.entries.cap.monotone (show b+1 ≤ inputBits raw+b+1 by omega)
  change _≤CounterTable.entries.cap.atN (b+1) at k
  change _≤P.atN (inputBits raw+b)+CounterTable.entries.cap.atN (inputBits raw+b+1)
  omega

def batch (raw : List Arc) (b r : ℕ) : Meter (List Tagged) :=
  let src:=base raw b
  let rows:=pairs.val src.val
  let all:=repeatRows rows r
  ⟨tagRows.val all.val,src.cost+pairs.cost src.val+all.cost+tagRows.cost all.val⟩

theorem batch_exact (raw : List Arc) (b r : ℕ) :
    (batch raw b r).val=tagged (p raw (key b r)) (c raw (key b r)) := by
  change tagRows.val (repeatRows (pairs.val (base raw b).val) r).val=_
  rw [base_value,untagged,repeated,←map_copies]
  exact retagged raw (key b r) |> fun h=> by simpa only [table,key_components] using h

end MostLikelyDelaunay.PrepRows
