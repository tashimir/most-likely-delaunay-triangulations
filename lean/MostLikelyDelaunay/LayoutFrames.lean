-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.GridDiskChoice

namespace MostLikelyDelaunay.LayoutFrames
open LayoutCode LayoutIndex LayoutLists LayoutFrameTools GridContourPeeling WordMachine

abbrev Fields := List ℕ × ℕ × ℕ × ℕ × List ℕ
def fields (s : Frame ℕ) : Fields := (s.before,s.left,s.centre,s.right,s.after)
def make (u : Fields) : Frame ℕ := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2⟩
instance : Rep (Frame ℕ) := ⟨fun s=>enc (fields s)⟩

def fromFields : Op Fields (Frame ℕ) := ⟨make,BuildCircuit.input.machine,fun u=>BuildCircuit.input.correct (enc u)⟩
def readFields : Op (Frame ℕ) Fields := ⟨fields,BuildCircuit.input.machine,fun u=>BuildCircuit.input.correct (enc u)⟩

def frameAt (pre xs : List ℕ) (i : ℕ) : Frame ℕ :=
  ⟨pre++xs.take i,(xs[i]?).getD 0,(xs[i+1]?).getD 0,(xs[i+2]?).getD 0,xs.drop (i+3)⟩

theorem generated (pre xs : List ℕ) :
    (List.range (xs.length-2)).map (frameAt pre xs)=framesFrom pre xs := by
  induction pre,xs using framesFrom.induct with
  | case1 pre a v b rest ih=>
    have hlen : (a::v::b::rest).length-2=(v::b::rest).length-2+1:=by simp
    rw [hlen,List.range_succ_eq_map,List.map_cons,List.map_map,framesFrom,←ih]
    rw [List.cons.injEq]
    constructor
    · simp [frameAt]
    · apply List.map_congr_left
      intro i _
      simp [frameAt,List.take_succ_cons,List.append_assoc]
  | case2 xs pre hs=>
    match xs with
    | []=>rfl
    | [_]=>rfl
    | [_,_]=>rfl
    | _::_::_::_=>exact (hs _ _ _ _ rfl).elim

private def one : Op (List ℕ×ℕ) (Frame ℕ) :=
  let get (k : ℕ) := (((snd.add (konst k)).pair fst).comp (nthD 0))
  ((snd.pair fst).comp takeOp).pair ((get 0).pair ((get 1).pair ((get 2).pair
    (((snd.add (konst 3)).pair fst).comp drop)))) |>.comp fromFields

theorem one_value (xs : List ℕ) (i : ℕ) : one.val (xs,i)=frameAt [] xs i := by
  change make (takeOp.val (i,xs),(xs.drop (i+0)).headD 0,(xs.drop (i+1)).headD 0,
    (xs.drop (i+2)).headD 0,xs.drop (i+3))=_
  simp only [take_value,frameAt,make,Nat.add_zero,List.nil_append,List.headD_eq_head?_getD,List.head?_drop]

def frames : Op (List ℕ) (List (Frame ℕ)) :=
  let count:=(LayoutCode.length.pair (konst 2)).comp sub
  (var.pair (count.comp range)).comp one.mapE

theorem frames_value (xs : List ℕ) : frames.val xs=framesFrom [] xs := by
  change (List.range (xs.length-2)).map (fun i=>one.val (xs,i))=_
  simp only [one_value,generated]

end MostLikelyDelaunay.LayoutFrames
