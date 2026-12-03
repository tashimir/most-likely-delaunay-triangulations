-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GraphScan
import MostLikelyDelaunay.ClassesEncoding

namespace MostLikelyDelaunay.EmptyPred
open GraphScan WordMachine ClassesEncoding

private def zeroWord : Word→Bool
  | [false]=>true
  | true::false::bs=>zeroWord bs
  | _=>false

private theorem parse_empty (w : Word) : Words.parse w=some [] ↔ w=[] := by
  cases w with
  | nil=>simp [Words.parse]
  | cons b w=>
    cases b with
    | false=>simp only [Words.parse,List.cons_ne_nil,iff_false]
             cases Words.parse w <;> simp
    | true=>
      cases w with
      | nil=>simp [Words.parse]
      | cons v w=>
        rw [Words.parse]
        cases h:Words.parse w with
        | none=>change none=some ([]:List ℕ) ↔ _;simp
        | some vs=>cases vs with
          | nil=>change none=some ([]:List ℕ) ↔ _;simp
          | cons n ns=>change some (Nat.bit v n::ns)=some [] ↔ _;simp

private theorem zero_parse (w : Word) : zeroWord w=true ↔ Words.parse w=some [0] := by
  induction w using Words.parse.induct with
  | case1=>decide
  | case2 xs _=>
    rw [Words.parse]
    cases xs with
    | nil=>decide
    | cons b xs=>
      change false=true ↔ _
      have no:=((parse_empty (b::xs)).not).2 (by simp)
      cases h:Words.parse (b::xs) with
      | none=>decide
      | some vs=>cases vs with
                 | nil=>contradiction
                 | cons=>simp
  | case3=>decide
  | case4 b xs ih=>
    rw [Words.parse]
    cases b with
    | false=>
      change zeroWord xs=true ↔ _
      rw [ih]
      cases h:Words.parse xs with
      | none=>decide
      | some vs=>
        cases vs with
        | nil=>decide
        | cons n ns=>
          change some (n::ns)=some [0] ↔ some (Nat.bit false n::ns)=some [0]
          simp [Nat.bit]
    | true=>
      change false=true ↔ _
      cases h:Words.parse xs with
      | none=>decide
      | some vs=>
        cases vs with
        | nil=>decide
        | cons n ns=>
          change false=true ↔ some (Nat.bit true n::ns)=some [0]
          simp [Nat.bit]

private theorem pairs_empty (vs : List ℕ) : (pairs vs).val=some [] ↔ vs=[] := by
  cases vs with
  | nil=>decide
  | cons x vs=>
    cases vs with
    | nil=>change none=some ([]:List GridEdgeListProducer.Arc) ↔ _;simp
    | cons y vs=>
      change (Option.map (fun rest=>(x,y)::rest) (pairs vs).val)=some [] ↔ _
      cases (pairs vs).val <;> simp

theorem zero_input (w : Word) : zeroWord w=true ↔ (decode w).val=([],0) := by
  rw [zero_parse,←Words.read_value]
  change (Words.read w).val=some [0] ↔ (unpack (Words.read w).val).val=_
  cases h:(Words.read w).val with
  | none=>decide
  | some vs=>
    cases vs with
    | nil=>decide
    | cons n vs=>
      cases h₂:(pairs vs).val with
      | none=>
        have ne:vs≠[]:=fun e=>by subst vs;contradiction
        simp [unpack,h₂,ne]
      | some es=>
        have eq:es=[] ↔ vs=[]:=by rw [←pairs_empty,h₂,Option.some.injEq]
        simp [unpack,h₂,eq,and_comm]

def pass : Pass 3 where
  move q b:= (match q.val with
    | 0=>if b then 1 else 2
    | 1=>if b then 3 else 0
    | _=>3,none)
  finish q:=some (q==2)

private theorem dead (w : Word) : scan pass 3 w=[false] := by
  induction w with
  | nil=>rfl
  | cons b w ih=>exact ih

private theorem marked (w : Word) : scan pass 2 w=[decide (w=[])] := by
  cases w with
  | nil=>rfl
  | cons b w=>exact dead w

theorem test (w : Word) : scan pass 0 w=[zeroWord w] := by
  induction w using Words.parse.induct with
  | case1=>rfl
  | case2 xs _=>cases xs with
                | nil=>rfl
                | cons b bs=>exact dead bs
  | case3=>rfl
  | case4 b w ih=>
    cases b
    · exact ih
    · exact dead w

theorem native_test (w r : Word) : (execute (GraphScan.machine pass) w r).val=
  [decide ((decode w).val=([],0))] := by
  rw [execute_scan,test]
  have H:=zero_input w
  cases h:zeroWord w <;> simp_all

end MostLikelyDelaunay.EmptyPred
