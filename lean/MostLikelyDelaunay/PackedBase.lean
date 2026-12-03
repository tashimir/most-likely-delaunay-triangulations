-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.GridDiskPackedTables
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.NumericWire
import MostLikelyDelaunay.MapEnv

namespace MostLikelyDelaunay.PackedBase
open GridEdgeListProducer GridComponentSeparation PlaneLayoutGrid WordMachine
open CompileUnary (tally)
open CompilePair (pairWord)
open CompileLists (pack)
open BuildCircuit

def coord (p : Coord) := pairWord p.1.bits p.2.bits
def row (p : ℕ×Coord) := pairWord (tally p.1) (coord p.2)
def table (c : Table) := pack row c
def bank (cs : List Table) := pack table cs

def on2 (x y : Wire) (m : Machine) : Wire where
  val w := (execute m (x.val w) (y.val w)).val
  machine := CompileFirst.binary x.machine y.machine m
  correct w := by rw [CompileFirst.run_binary,x.correct,y.correct]
theorem val2 (x y : Wire) (m : Machine) (w : Word) :
    (on2 x y m).val w=(execute m (x.val w) (y.val w)).val := rfl

theorem pair_size (x y : Word) : (pairWord x y).length=2*x.length+1+y.length := by
  simp [pairWord,Bootstrap.record_size]

theorem record_size (f : α→Word) (r : α) (rs : List α) :
    (pack f (r::rs)).length=2*(f r).length+1+(pack f rs).length := pair_size _ _

theorem table_cons (p : ℕ×Coord) (c : Table) :
    (table (p::c)).length=2*(row p).length+1+(table c).length := record_size ..
theorem bank_cons (c : Table) (cs : List Table) :
    (bank (c::cs)).length=2*(table c).length+1+(bank cs).length := record_size ..
theorem table_append (c d : Table) : table (c++d)=table c++table d := CompileLists.pack_append ..
theorem bank_append (cs ds : List Table) : bank (cs++ds)=bank cs++bank ds := CompileLists.pack_append ..

theorem row_size (p : ℕ×Coord) : (row p).length=2*p.1+1+(2*p.2.1.bits.length+1+p.2.2.bits.length) := by
  simp only [row,coord,pair_size,tally,List.length_replicate]

theorem bit_mono {a b : ℕ} (h:a≤b) : a.bits.length≤b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp (le_refl b.size)))

theorem bits_add (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have u : a<2^(a.size+b.size):=(Nat.size_le.mp (le_refl a.size)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have v : b<2^(a.size+b.size):=(Nat.size_le.mp (le_refl b.size)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.pow_succ];omega

def mx (c : Table) := (c.map (fun p=>p.2.1)).max?.getD 0
theorem mx_cons (p : ℕ×Coord) (c : Table) : mx (p::c)=max p.2.1 (mx c) := by
  simp only [mx,List.map_cons,List.max?_cons]
  cases (c.map (fun p=>p.2.1)).max? <;> simp [max_comm]
theorem mx_le (c : Table) : (mx c).bits.length≤(table c).length := by
  induction c with
  | nil=>rfl
  | cons p c ih=>
    rw [mx_cons,table_cons,row_size]
    rcases le_total p.2.1 (mx c) with h|h
    · rw [max_eq_right h];omega
    · rw [max_eq_left h];omega

theorem span_bits (c : Table) : (span c).bits.length≤(table c).length+2 := by
  change (mx c+1).bits.length≤_
  have h:=bits_add (mx c) 1
  have h1:(1:ℕ).bits.length=1:=rfl
  have h2:=mx_le c
  omega

end MostLikelyDelaunay.PackedBase
