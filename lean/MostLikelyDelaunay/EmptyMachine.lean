-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CoinsReply
import MostLikelyDelaunay.TMSelect

namespace MostLikelyDelaunay.EmptyMachine
open WordMachine TMTable TMCall TMSelect TMBranch

def literal : Word→Routine
  | []=>skip
  | b::bs=>seq (changeW .keep (some b)) (literal bs)

theorem emit_all (v x r o : Word) : Contract (literal v) (3*v.length)
    ⟨x,r,[],o⟩ ⟨x,r,[],v.reverse++o⟩ := by
  induction v generalizing o with
  | nil=>exact skip_ok _
  | cons b bs ih=>
    have run:=(changeW_ok .keep (some b) x r [] o).seq (ih (b::o))
    simpa only [literal,List.reverse_cons,List.length_cons,Nat.mul_succ,List.append_assoc,List.singleton_append,
      show 2+(3*bs.length+1)=3*bs.length+3 by omega] using run

private theorem raw {p : Routine} (c d : ℕ) (x r : Word) {n z}
    (runs : Contract p n ⟨x,r,[],[]⟩ z) (fits : n≤c*(x.length+r.length+1)^d) :
    (execute (compile p.control (c+d)) x r).val=z.outRev.reverse := by
  let m:=compile p.control (c+d)
  have init : tapeMatch (start m x r) ⟨x,r,[],[]⟩ :=
    ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  obtain ⟨f,path,stop,ends⟩:=runs (start m x r) rfl init
  exact (TMLink.execute_bounded _ c d x r path stop fits).trans (congrArg List.reverse ends.2.2.2)

def fixed (v : Word) :=compile (literal v).control (3*v.length+0)

theorem fixed_ok (v x r : Word) : (execute (fixed v) x r).val=v := by
  simpa only [fixed,List.append_nil,List.reverse_reverse] using raw (3*v.length) 0 x r (emit_all v x r []) (by simp)

def flag (h : Heads) :=(h.2.1==some true)&&(h.2.2==some true)

private def report :=choose flag (changeW .pop (some true)) (changeW .pop (some false))

private theorem report_ok (x : Word) (a b : Bool) :
    Contract report 3 ⟨x,[a],[b],[]⟩ ⟨x,[a],[],[a&&b]⟩ := by
  cases a <;> cases b <;>
   first | exact choose_true flag _ _ (by rfl) (changeW_ok .pop _ _ _ _ [])
         | exact choose_false flag _ _ (by rfl) (changeW_ok .pop _ _ _ _ [])

def test:=seq (fromStacks CoinsReply.code) report
def boolReply :=compile test.control (8+1)

theorem boolReply_ok (reply : Word) (yes_ : Bool) :
    (execute boolReply reply [yes_]).val=[yes_ && (FaceWire.decode reply).val.isSome] := by
  have h:=(CoinsReply.native_check reply [yes_] []).seq (report_ok reply yes_ _)
  exact raw 8 1 _ _ h (by simp only [pow_one,List.length_cons,List.length_nil];omega)

def flipRow {s} (row : Rule s) : Rule s :=
  ⟨row.state,row.readR,row.readX,row.readW,row.next,row.r,row.x,row.w,row.emit⟩

def flip (p : Machine) : Machine :=⟨p.states,p.rules.map flipRow,p.exponent⟩

def turn {s} (c : Config s) : Config s:=⟨c.state,c.r,c.x,c.w,c.outRev⟩

private theorem find_turn {s} (l : List (Rule s)) (c : Config s) :
    (l.map flipRow).find? (turn c).matches=(l.find? c.matches).map flipRow := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have eq : (turn c).matches (flipRow a)=c.matches a := by
      simp [turn,flipRow,Config.matches,Bool.and_left_comm,Bool.and_comm]
    simp only [List.map_cons,List.find?_cons,eq]
    split <;> simp [ih]

private theorem simulate_turn (p : Machine) (fuel : List Unit) (c : Config p.states) :
    (simulate (flip p) fuel (turn c)).val=(simulate p fuel c).val := by
  induction fuel generalizing c with
  | nil=>rfl
  | cons u us ih=>
    simp only [simulate,flip,find_turn]
    cases h:p.rules.find? c.matches with
    | none=>rfl
    | some row=>exact ih (c.next row)

theorem flip_run (p : Machine) (x r : Word) :
    (execute (flip p) x r).val=(execute p r x).val := by
  change (simulate (flip p) (clock (base x r) p.exponent).val (turn (start p r x))).val.reverse=_
  rw [show base x r=base r x by unfold base; rw [Nat.add_comm x.length r.length],simulate_turn]
  rfl

end MostLikelyDelaunay.EmptyMachine
