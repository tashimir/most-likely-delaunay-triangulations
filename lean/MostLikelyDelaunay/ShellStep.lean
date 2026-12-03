-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutScan
import MostLikelyDelaunay.Shell

namespace MostLikelyDelaunay.ShellStep
open LayoutCode ShellCode LayoutIndex
open Shell (advance query)

private def choices : Op S (List LayoutScan.Result) :=
  (var.L.R.pair (var.R.L.L.pair var.R.L.R)).comp LayoutScan.next
private def accept : Op (S×LayoutScan.Result) S :=
  fst.L.pair (snd.R.pair ((snd.L.pair fst.R.R).comp cons))
def op : Op S S :=
  let answer:=choices.comp (hd ((0,0,0),[],[]))
  (choices.comp length).test injectNat (konst 0) var ((var.pair answer).comp accept)

theorem value (s : S) : op.val s=advance s := by
  obtain ⟨⟨d,T⟩,⟨xs,o⟩,acc⟩:=s
  have e:=LayoutScan.next_ok T xs o
  change choices.val (st d T xs o acc)=(query T xs o |>.map (LayoutScan.result xs)).toList at e
  change (if (choices.val (st d T xs o acc)).length=0 then st d T xs o acc
    else accept.val (st d T xs o acc,(choices.val (st d T xs o acc)).headD _))=_
  rw [e]
  cases h:query T xs o with
  | none=>simp [advance,h,st]
  | some fm=>
    obtain ⟨f,mid⟩:=fm
    change _=advance (st d T xs o acc)
    exact (Shell.chosen d T xs o acc h).symm

end MostLikelyDelaunay.ShellStep
