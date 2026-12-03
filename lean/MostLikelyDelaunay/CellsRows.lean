-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.CounterTable
import MostLikelyDelaunay.CellsBase
import MostLikelyDelaunay.CellsTranslate

namespace MostLikelyDelaunay.CellsRows
open GridCurves FaceCost FaceCost.Code Enumerated SingleConstruction
open GridEdgeListProducer GridSparseLabelBits BitArithmeticWords RationalClearance RationalClearanceBits
open CellsBase CellsTranslate

open scoped CounterTable

set_option maxHeartbeats 1000000
attribute [local irreducible] physical GridSparseLabelBits.inputBits Enumerated.table

def dyadic := CounterTable.powerLoop (1/2)
theorem dyadic_val (j : ℕ) : (dyadic j).val=scale j := CounterTable.power_value _ _

private theorem db (j : ℕ) : RationalClearanceBits.bounded (scale j) j := by
  have half : RationalClearanceBits.bounded (1/2:ℚ) 1 := divide (show RationalClearanceBits.bounded 1 0 by unfold RationalClearanceBits.bounded; decide)
    (show RationalClearanceBits.bounded 2 1 by unfold RationalClearanceBits.bounded; decide)
  induction j with
  | zero => simpa [scale] using (show RationalClearanceBits.bounded (1:ℚ) 0 by unfold RationalClearanceBits.bounded; decide)
  | succ j ih =>
    change RationalClearanceBits.bounded ((1/2:ℚ)^(j+1)) (j+1)
    rw [pow_succ];exact times_bound ih half

theorem dyadic_width (j : ℕ) : width (scale j)≤j+1 := widthBound (db j)
def dp : P := .comp CounterTable.scaleC.cap (.plus .var (.k 1))
theorem dyadic_cost (j : ℕ) : (dyadic j).cost≤dp.atN j :=
  (Nat.le_add_left _ _).trans (CounterTable.scaleC.valid j)

theorem ordinal (n : ℕ) : width (n:ℚ)≤n+2 := by
  change (height (n:ℚ)).log2+1≤n+2
  have a:=Nat.log2_le_self (height (n:ℚ))
  simp only [height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast] at a ⊢
  omega

def read (raw : List Arc) (cap : ℕ) (entries : List Entry) (i : Fin entries.length) : Meter Tagged :=
  let q:=entries.get i
  let a:=dyadic q.1
  let b:=dyadic q.2.1
  let z:=physical raw a.val b.val
  let scan:=(entries.length+1)*(30*(cap+1)+entries.length+1)^2
  ⟨((i.val:ℚ),z.val),a.cost+b.cost+z.cost+scan+width (i.val:ℚ)+3⟩

private theorem limits {cap : ℕ} (q : Entry) (h : q∈table cap) : q.1≤cap ∧ q.2.1≤cap := by
  have z := (Finset.mem_filter.mp ((listed _ _).1 h)).1
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range] at z
  omega

def read_rows (raw : List Arc) (cap : ℕ) := read raw cap (table cap)

theorem read_val (raw : List Arc) (cap : ℕ) (i : Fin (table cap).length) :
    (read_rows raw cap i).val=((i.val:ℚ),p raw cap i,c raw cap i) := by
  simp only [read_rows,read,dyadic_val,CellsBase.value,p,c]

theorem row_cost : ∃ H : P, ∀ raw : List Arc,∀ cap : ℕ, Degree raw → Simple raw → Planar raw →
    ∀ i : Fin (table cap).length, width (read_rows raw cap i).val+(read_rows raw cap i).cost≤H.atN (inputBits raw+cap) := by
  obtain ⟨C,k,works⟩:=CellsBase.polynomial
  let B : P := .times (.k 13) (powP (.plus .var (.k 1)) 3)
  let phys : P := .times (.k C) (powP (.plus (.times (.k 3) .var) (.k 13)) k)
  let scan : P := .times (.plus B (.k 1)) (powP (.plus (.times (.k 30) (.plus .var (.k 1))) (.plus B (.k 1))) 2)
  let H : P := .plus (.plus phys (.times (.k 2) dp)) (.plus scan (.plus (.times (.k 2) B) (.k 8)))
  refine ⟨H,fun raw cap hd hs hp i=>?_⟩
  let N:=inputBits raw+cap
  let q:=(table cap).get i
  have lim:=limits q ((table cap).get_mem i)
  have l1 : q.1≤N := by dsimp [N];omega
  have l2 : q.2.1≤N := by dsimp [N];omega
  have a:=(dyadic_cost q.1).trans (dp.monotone l1)
  have b:=(dyadic_cost q.2.1).trans (dp.monotone l2)
  have length : (table cap).length≤B.atN N := (size cap).trans (by
    simp only [B,P.atN,powP_at];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N];omega) 3))
  have ix:= i.isLt
  have oi:=ordinal i.val
  have s:=(valid ((table cap).get_mem i))
  have x:=works raw s.1 s.2 hd hs hp
  have input : GridSparsePipeline.inputSize raw (scale q.1) (scale q.2.1)+1≤3*N+13 := by
    have := dyadic_width q.1;have := dyadic_width q.2.1
    dsimp only [GridSparsePipeline.inputSize,N];omega
  have w : width (physical raw (scale q.1) (scale q.2.1)).val+(physical raw (scale q.1) (scale q.2.1)).cost≤phys.atN N := by
    apply x.trans; simp only [phys,P.atN,powP_at];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left input k)
  have sc : ((table cap).length+1)*(30*(cap+1)+(table cap).length+1)^2≤scan.atN N := by
    change _≤(B.atN N+1)*(30*(N+1)+(B.atN N+1))^2
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by dsimp [N] at *;omega) 2)
  change width (i.val:ℚ)+width (physical raw (dyadic q.1).val (dyadic q.2.1).val).val+1+
    ((dyadic q.1).cost+(dyadic q.2.1).cost+(physical raw (dyadic q.1).val (dyadic q.2.1).val).cost+
    ((table cap).length+1)*(30*(cap+1)+(table cap).length+1)^2+width (i.val:ℚ)+3)≤
    phys.atN N+2*dp.atN N+(scan.atN N+(2*B.atN N+8))
  simp only [dyadic_val]
  omega

def gather (f : ι → Meter Tagged) : List ι → Meter (List Tagged)
  | [] => ⟨[],1⟩
  | i::is => let a:=f i; let b:=gather f is; ⟨a.val::b.val,a.cost+b.cost+width a.val+3⟩

theorem gathered (f : ι → Meter Tagged) (xs : List ι) :
    (gather f xs).val=xs.map (fun i=>(f i).val) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [gather,List.map_cons,ih]

private theorem gather_bound (f : ι→Meter Tagged) (B : ℕ) (h : ∀ i,width (f i).val+(f i).cost≤B) (xs : List ι) :
    width (gather f xs).val+(gather f xs).cost≤xs.length*(2*B+4)+2 := by
  induction xs with
  | nil => simp [gather,width,listWidth]
  | cons a as ih =>
    change width (f a).val+1+width (gather f as).val+((f a).cost+(gather f as).cost+width (f a).val+3)≤(as.length+1)*(2*B+4)+2
    have := h a
    rw [Nat.add_mul,one_mul];omega

def batch (raw : List Arc) (cap : ℕ) (entries : List Entry) : Meter (List Tagged) :=
  let z:=gather (read raw cap entries) (List.finRange entries.length)
  ⟨z.val,z.cost+4*(entries.length+1)^3⟩

theorem batch_exact (raw : List Arc) (cap : ℕ) : (batch raw cap (table cap)).val=tagged (p raw cap) (c raw cap) := by
  change (gather (read_rows raw cap) (List.finRange _)).val=_
  rw [gathered]
  exact congrArg (fun f => (List.finRange _).map f) (funext (read_val raw cap))

theorem polynomial : ∃ P₀ : P,∀ raw : List Arc,∀ cap : ℕ, Degree raw → Simple raw → Planar raw →
    width (batch raw cap (table cap)).val+(batch raw cap (table cap)).cost≤P₀.atN (inputBits raw+cap) := by
  obtain ⟨H,h⟩:=row_cost
  let B : P:=.times (.k 13) (powP (.plus .var (.k 1)) 3)
  let full : P:=.plus (.plus (.times B (.plus (.times (.k 2) H) (.k 4))) (.k 2))
    (.times (.k 4) (powP (.plus B (.k 1)) 3))
  refine ⟨full,fun raw cap hd hs hp=>?_⟩
  let N:=inputBits raw+cap
  have length : (table cap).length≤B.atN N := (size cap).trans (by
    simp only [B,P.atN,powP_at];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N];omega) 3))
  have g:=gather_bound _ (H.atN N) (h raw cap hd hs hp) (List.finRange (table cap).length)
  rw [List.length_finRange] at g
  change width (gather (read_rows raw cap) _).val+((gather (read_rows raw cap) _).cost+4*((table cap).length+1)^3)≤_
  rw [←Nat.add_assoc]
  apply (Nat.add_le_add_right g (4*((table cap).length+1)^3)).trans
  simp only [full,P.atN,powP_at]
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 2
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right length 1) 3)

end MostLikelyDelaunay.CellsRows
