-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutCandidate
import MostLikelyDelaunay.LayoutFrames

namespace MostLikelyDelaunay.LayoutScan
open LayoutCode LayoutLists LayoutFrameTools LayoutFrames
open GridContourPeeling

abbrev Table := List (ℕ×List ℕ)
abbrev Req := Table × List ℕ × List ℕ
abbrev Entry := Frame ℕ × List ℕ
abbrev Result := (ℕ×ℕ×ℕ) × (List ℕ×List ℕ)

private def gathered : Op (Req×Frame ℕ) (List (List ℕ)) :=
  let f:=snd.comp readFields
  let left:=f.R.L
  let c:=f.R.R.L
  let right:=f.R.R.R.L
  let tail:=(right.pair f.R.R.R.R).comp cons
  let start:=(f.L.pair ((left.pair (konst [])).comp cons)).comp app
  let outline:=(start.pair ((c.pair tail).comp cons)).comp app
  let ns:=(c.pair fst.L).comp (lookup injectNat [])
  let filtered:=(fst.R.L.pair ns).comp filterActive
  (left.pair (right.pair (outline.pair filtered))).comp LayoutCandidate.candidate

private theorem gathered_value (tbl : Table) (active outer : List ℕ) (s : Frame ℕ) :
    gathered.val ((tbl,active,outer),s)=(candidate s (((tbl.lookup s.centre).getD []).filter (fun w=>decide (w∈active)))).toList := by
  change LayoutCandidate.candidate.val (s.left,s.right,s.outline,filterActive.val (active,(tbl.lookup s.centre).getD []))=_
  rw [filter_value,LayoutCandidate.candidate_ok]

private def each : Op (Req × Frame ℕ) (List Entry) :=
  (snd.pair gathered).comp ((fst.pair snd).mapE)

private theorem each_value (tbl : Table) (active outer : List ℕ) (s : Frame ℕ) :
    each.val ((tbl,active,outer),s)=((candidate s (((tbl.lookup s.centre).getD []).filter (fun w=>decide (w∈active)))).map (fun mid=>(s,mid))).toList := by
  change (gathered.val ((tbl,active,outer),s)).map (fun mid=>(s,mid))=_
  rw [gathered_value]; cases candidate s _ <;> rfl

def first : Op Req (List Entry) :=
  ((var.pair (snd.R.comp frames)).comp each.flatE).comp headOpt

private theorem search (f : α→Option β) (xs : List α) :
    (xs.flatMap (fun x=>(f x).toList)).head?=xs.findSome? f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:f x <;> simp [h,ih]

theorem first_ok (tbl : Table) (active outer : List ℕ) :
    first.val (tbl,active,outer)=(GridDiskFan.scan (fun v=>((tbl.lookup v).getD []).filter (fun w=>decide (w∈active))) outer).toList := by
  change headOpt.val ((frames.val outer).flatMap (fun s=>each.val ((tbl,active,outer),s)))=_
  rw [headOpt_value,frames_value]
  simp only [each_value,search,GridDiskFan.scan]

def result (active : List ℕ) (e : Entry) : Result :=
  ((e.1.centre,e.1.left,e.1.right),active.erase e.1.centre,e.1.before++e.1.left::(e.2++e.1.right::e.1.after))

private def move : Op (List ℕ × Entry) Result :=
  let f:=snd.L.comp readFields
  let left:=f.R.L
  let centre:=f.R.R.L
  let right:=f.R.R.R.L
  let post:=(snd.R.pair ((right.pair f.R.R.R.R).comp cons)).comp app
  (centre.pair (left.pair right)).pair (((centre.pair fst).comp eraseOp).pair ((f.L.pair ((left.pair post).comp cons)).comp app))

private theorem move_value (active : List ℕ) (e : Entry) : move.val (active,e)=result active e := by
  change ((e.1.centre,e.1.left,e.1.right),eraseOp.val (e.1.centre,active),_)=_
  rw [erase_value];rfl

def next : Op Req (List Result) := (snd.L.pair first).comp move.mapE

theorem next_ok (tbl : Table) (active outer : List ℕ) :
    next.val (tbl,active,outer)=((GridDiskFan.scan (fun v=>((tbl.lookup v).getD []).filter (fun w=>decide (w∈active))) outer).map (result active)).toList := by
  change (first.val (tbl,active,outer)).map (fun e=>move.val (active,e))=_
  simp only [first_ok,move_value]
  cases GridDiskFan.scan (fun v=>((tbl.lookup v).getD []).filter (fun w=>decide (w∈active))) outer <;> rfl

end MostLikelyDelaunay.LayoutScan
