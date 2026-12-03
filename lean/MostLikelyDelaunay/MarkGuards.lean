-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.MarkDistinct
import MostLikelyDelaunay.MarkExtrema

set_option maxHeartbeats 1500000
namespace MostLikelyDelaunay.MarkGuards
open LayoutCode LayoutLists SiteFractions GuardTriangle

private def frac (x y d : ℕ) : Frac := ((⟨x⟩,⟨y⟩),⟨d⟩)
private def scales : Corner → XY
  | .left=>(frac 0 11 2,frac 0 7 2)
  | .right=>(frac 11 0 2,frac 0 7 2)
  | .top=>(whole 0 0,frac 13 0 2)

private def span : Op Frac Frac := addF native var (konst (whole 1 0))
private def mid (c : Corner) : Op Frac XY :=
  (mulF native (konst (scales c).1) span).pair (mulF native (konst (scales c).2) span)
private def rad : Op Frac Frac := mulF native span (konst (frac 1 0 4))

private theorem span_ok (h : Frac) (v : proper h) : proper (span.val h) ∧ val (span.val h)=val h+1 := by
  have e:=add_val native var (konst (whole 1 0)) h v (whole_ok 1 0)
  change val (span.val h)=val h+val (whole 1 0) at e
  exact ⟨(add_ok ..).2 ⟨v,whole_ok 1 0⟩,by rw [e];simp⟩

private theorem mid_val (h : Frac) (v : proper h) (c : Corner) :
    good ((mid c).val h) ∧ xy ((mid c).val h)=(GuardCost.midC c).val (val h) := by
  obtain ⟨ok,vv⟩:=span_ok h v
  have goodS : good (scales c) := by cases c <;> simp [good,proper,scales,frac,whole]
  constructor
  · exact ⟨(mul_ok ..).2 ⟨goodS.1,ok⟩,(mul_ok ..).2 ⟨goodS.2,ok⟩⟩
  · rw [GuardCost.midC_val]
    change (val ((mulF native _ span).val h),val ((mulF native _ span).val h))=_
    rw [mul_val,mul_val,vv]
    change (val (scales c).1*(val h+1),val (scales c).2*(val h+1))=
      (((lower (val h) c).1+(upper (val h) c).1)/2,((lower (val h) c).2+(upper (val h) c).2)/2)
    cases c <;> apply Prod.ext <;> dsimp [scales,frac,val,whole,GuardTriangle.lower,GuardTriangle.upper] <;> ring

private theorem rad_val (h : Frac) (v : proper h) :
    proper (rad.val h) ∧ val (rad.val h)=(val h+1)/4 := by
  obtain ⟨ok,vv⟩:=span_ok h v
  refine ⟨(mul_ok ..).2 ⟨ok,by change (4:ℕ)≠0;decide⟩,?_⟩
  unfold rad
  rw [mul_val,vv]
  change _*((1-0:ℚ)/4)=_
  ring

private def step (c : Corner) : Op (List XY × Frac) (List XY × Frac) :=
  let picked:=(fst.pair ((snd.comp (mid c)).pair (snd.comp rad))).comp MarkDistinct.select
  ((fst.pair (picked.comp CandidateLists.single)).comp app).pair snd

private theorem step_val (c : Corner) (xs : List XY) (h : Frac) (ok : ∀ p∈xs,good p) (v : proper h) :
    (∀ p∈((step c).val (xs,h)).1,good p) ∧
    (((step c).val (xs,h)).1.map xy)=xs.map xy ++ [GuardInsertion.pick (xs.map xy).toFinset (val h) c] := by
  let picked:=MarkDistinct.select.val (xs,(mid c).val h,rad.val h)
  obtain ⟨hm,em⟩:=mid_val h v c
  obtain ⟨hr,er⟩:=rad_val h v
  obtain ⟨hg,eg⟩:=MarkDistinct.selector xs _ _ hm hr ok
  change (∀ p∈xs++[picked],good p) ∧ (xs++[picked]).map xy=_
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with u|u
    · exact ok p u
    · exact (List.mem_singleton.mp u) ▸ hg
  · simp only [List.map_append,List.map_cons,List.map_nil,picked,eg,em,er]
    rw [GuardCost.midC_val]
    rfl

def run : Op (List XY × List XY) (List XY) :=
  ((fst.pair MarkExtrema.width).comp (step .left)).comp (step .right) |>.comp (step .top) |>.L

theorem guarded (xs cs : List XY) (ok : ∀ p∈xs++cs,good p) :
    (∀ p∈run.val (xs,cs),good p) ∧ (run.val (xs,cs)).map xy=GuardedCompletion.guarded (xs.map xy) (cs.map xy) := by
  let h:=MarkExtrema.width.val (xs,cs)
  obtain ⟨hv,hq⟩:=MarkExtrema.width_val xs cs ok
  let l:=((step .left).val (xs,h)).1
  let r:=((step .right).val (l,h)).1
  obtain ⟨hl,el⟩:=step_val .left xs h (fun p hp=>ok p (List.mem_append_left _ hp)) hv
  obtain ⟨hr,er⟩:=step_val .right l h hl hv
  obtain ⟨ht,et⟩:=step_val .top r h hr hv
  have first : (step .left).val (xs,h)=(l,h):=rfl
  have second : (step .right).val (l,h)=(r,h):=rfl
  have runEq : run.val (xs,cs)=((step .top).val (r,h)).1 := by
    simp only [run,Op.L,Op.comp,Op.pair,fst,h]
    rw [first,second]
  rw [runEq]
  refine ⟨ht,?_⟩
  rw [et]
  change r.map xy=l.map xy++_ at er
  change l.map xy=xs.map xy++_ at el
  rw [er,el]
  dsimp only [h]
  rw [hq]
  simp [GuardedCompletion.guarded,GuardedCompletion.guards,GuardInsertion.build,List.append_assoc,
    Finset.insert_comm]

end MostLikelyDelaunay.MarkGuards
