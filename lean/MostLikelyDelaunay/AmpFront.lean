-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SiteBudget
import MostLikelyDelaunay.GeomTable

namespace MostLikelyDelaunay.AmpFront
open LayoutCode LayoutLists CellRows SingleSchedule
open ScheduleFront (Header)
open scoped ParamArithmetic

abbrev DataHeader := (ℕ × ℕ) × (ℕ × ℕ)
def fields (u : Header) : DataHeader := ((u.m,u.cap),u.h,u.reps)

private def schedule (F : Constants) (k : ℕ) : Op (ℕ×ℕ) (ℕ×ℕ) :=
  ⟨(RepeatedSchedule.program F k).val,(ScheduleMachine.planN F k).machine,(ScheduleMachine.planN F k).correct⟩

def header (F : Constants) (k : ℕ) : Op Data DataHeader :=
  (SiteBudget.pairOf F).comp (var.pair (schedule F k))

theorem via_raw (F : Constants) (k : ℕ) (P : PlaneLayoutGrid.GridInput n m)
    (raw : List GridEdgeListProducer.Arc) (verts : (GridSparseLabels.names raw).length=n)
    (edgesN : raw.length=m) :
    (header F k).val (points P,edges P)=fields (ScheduleFront.run F k raw).val := by
  have eq : (SiteBudget.pairOf F).val (points P,edges P)=(ParamFront.run F raw).val := by
    rw [SiteBudget.via_grid]
    change (ParamFront.program F).val (n,m)=(ParamFront.program F).val
      ((GridSparseLabelBits.compress raw).val.1.length,raw.length)
    rw [(GridSparseLabelBits.compressed raw).1,verts,edgesN]
  exact congrArg (fun v=>(v,(RepeatedSchedule.program F k).val v)) eq

theorem exact_header (F : Constants) (k : ℕ) (P : PlaneLayoutGrid.GridInput n m)
    (raw : List GridEdgeListProducer.Arc) (verts : (GridSparseLabels.names raw).length=n)
    (edgesN : raw.length=m) (he : 0<F.exponent) (hc : 0<F.c) :
    let u:=Suitable.budget raw
    let c:=SingleSchedule.bound F raw
    let p:=RepeatedSchedule.plan F k u c
    (header F k).val (points P,edges P)=((u,c),p.h,p.reps) := by
  rw [via_raw F k P raw verts edgesN,ScheduleFront.correct F k he hc raw]
  rfl

def code : Op (ℕ×ℕ) ℕ :=
  let aa:=(fst.pair fst).comp LatticeNormalize.mulU
  let bb:=(snd.pair snd).comp LatticeNormalize.mulU
  choose ((fst.add (konst 1)).pair snd |>.comp le) (bb.add fst) ((aa.add fst).add snd)

theorem encodes (cap reps : ℕ) : code.val (cap,reps)=Nat.pair cap reps := by
  change (if decide (cap+1≤reps) then reps*reps+cap else cap*cap+cap+reps)=_
  simp only [Nat.pair,decide_eq_true_eq,Nat.succ_le_iff]

end MostLikelyDelaunay.AmpFront
