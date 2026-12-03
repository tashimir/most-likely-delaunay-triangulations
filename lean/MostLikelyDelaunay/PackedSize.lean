-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PackedBase

namespace MostLikelyDelaunay.PackedSize
open GridEdgeListProducer GridComponentSeparation PackedBase
open WordMachine
open CompilePair (pairWord)
open CompileLists (pack)
open Fold (state)

def next : (ℕ×Table)→Table→ℕ×Table := fun (k,a) c=>
  (k+span c,a++c.map (fun p=>(p.1,shift k p.2)))
def acc (s : ℕ×Table) := pairWord s.1.bits (table s.2)

def lastOffset : List Table→ℕ→ℕ
  | [],k=>k
  | c::cs,k=>lastOffset cs (k+span c)

theorem accumulated (cs : List Table) (k : ℕ) (xs : Table) :
    cs.foldl next (k,xs)=(lastOffset cs k,xs++combine cs k) := by
  induction cs generalizing k xs with
  | nil=>simp [lastOffset,combine]
  | cons c cs ih=>simp only [List.foldl_cons,next,ih,lastOffset,combine_start,List.append_assoc]

theorem offset_size (cs : List Table) (k : ℕ) :
    (lastOffset cs k).bits.length≤k.bits.length+3*(bank cs).length := by
  induction cs generalizing k with
  | nil=>exact Nat.le_add_right _ _
  | cons c cs ih=>
    rw [lastOffset,bank_cons]
    have a:=ih (k+span c)
    have b:=bits_add k (span c)
    have h:=span_bits c
    omega

private theorem row_shift (k : ℕ) (p : ℕ×Coord) :
    (row (p.1,shift k p.2)).length≤(row p).length+2*(k.bits.length+1) := by
  simp only [row_size,shift]
  have h:=bits_add p.2.1 k
  omega

theorem shifted_size (c : Table) (k H : ℕ) (h : k.bits.length≤H) :
    (table (c.map (fun p=>(p.1,shift k p.2)))).length≤(4*H+5)*(table c).length := by
  induction c with
  | nil=>simp [table,pack]
  | cons p c ih=>
    simp only [List.map_cons,table_cons]
    have z:=row_shift k p
    have a : 4*H+5≥4*(k.bits.length+1)+1 :=by omega
    calc
      _ ≤ (2*(row p).length+1)*(4*H+5)+(4*H+5)*(table c).length := by
        nlinarith only [z,a,ih,Nat.zero_le (H*(row p).length),Nat.zero_le (row p).length]
      _ = _ :=by ring

theorem combine_size (cs : List Table) (k H : ℕ) (h : k.bits.length+3*(bank cs).length≤H) :
    (table (combine cs k)).length≤(4*H+5)*(bank cs).length := by
  induction cs generalizing k with
  | nil=>simp [combine,table,bank,pack]
  | cons c cs ih=>
    rw [bank_cons] at h ⊢
    have a:=bits_add k (span c)
    have s:=span_bits c
    have t:=ih (k+span c) (by omega)
    have b:=shifted_size c k H (by omega)
    rw [combine_start,table_append,List.length_append]
    calc
      _ ≤ (4*H+5)*((table c).length+(bank cs).length) :=by rw [Nat.mul_add];omega
      _ ≤ _ :=Nat.mul_le_mul_left _ (by omega)

def width : FaceCost.P := .times (.k 80) (FaceCost.powP (.plus .var (.k 1)) 2)

theorem room (pre rest : List Table) :
    (state acc table (pre.foldl next (0,[])) rest).length ≤
      width.atN ((state acc table (0,[]) (pre++rest)).length+(pre++rest).length) := by
  let z:=(state acc table (0,[]) (pre++rest)).length+(pre++rest).length
  have len : (state acc table (0,[]) (pre++rest)).length=3+(bank pre).length+(bank rest).length := by
    change (pairWord (pairWord [] []) (bank (pre++rest))).length=_
    rw [bank_append,pair_size,pair_size,List.length_append]
    simp;omega
  have pr : (bank pre).length≤z:=by dsimp only [z];omega
  have tail : (bank rest).length≤z:=by dsimp only [z];omega
  have off:=offset_size pre 0
  change (lastOffset pre 0).bits.length≤0+3*(bank pre).length at off
  have sz:=combine_size pre 0 (3*z) (by change 0+3*(bank pre).length≤_;omega)
  have outsize: (table (combine pre 0)).length≤(4*(3*z)+5)*z :=
    sz.trans (Nat.mul_le_mul_left _ pr)
  rw [accumulated,List.nil_append]
  change (pairWord (pairWord (lastOffset pre 0).bits (table (combine pre 0))) (bank rest)).length≤80*(z+1)^2
  rw [pair_size,pair_size]
  nlinarith only [off,pr,tail,outsize,Nat.zero_le z,Nat.zero_le (z*z)]

end MostLikelyDelaunay.PackedSize
