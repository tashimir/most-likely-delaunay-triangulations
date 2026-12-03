-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.RepeatedSchedule

namespace MostLikelyDelaunay.ScheduleFront
open BitArithmeticWords SingleSchedule RepeatedSchedule PolynomialBounds GridEdgeListProducer GridSparseLabelBits

structure Header where
  m : ℕ
  cap : ℕ
  h : ℕ
  reps : ℕ

def units (x : Header) : ℕ := x.m+x.cap+x.h+x.reps+4

open scoped ParamArithmetic in
def run (F : Constants) (k : ℕ) (raw : List Arc) : Meter Header :=
  let u:=ParamFront.run F raw
  let p:=program F k
  let hr:=p.val u.val
  let x:Header:=⟨u.val.1,u.val.2,hr.1,hr.2⟩
  ⟨x,u.cost+p.cost u.val+units x+1⟩

theorem correct (F : Constants) (k : ℕ) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    let m:=Suitable.budget raw
    let b:=bound F raw
    let p:=plan F k m b
    (run F k raw).val=⟨m,b,p.h,p.reps⟩ := by
  dsimp only [run]
  rw [ParamFront.correct F he hc,RepeatedSchedule.evaluated]

open scoped ParamArithmetic in
theorem polynomial (F : Constants) (k : ℕ) :
    ∃ C d : ℕ,∀ raw, units (run F k raw).val+(run F k raw).cost≤C*(inputBits raw+1)^d := by
  let u (raw:List Arc):=ParamFront.run F raw
  let p:=RepeatedSchedule.program F k
  obtain ⟨C,d,h⟩:=ParamFront.polynomial F
  have first : Bound inputBits (fun g=>(u g).val.1+(u g).val.2+(u g).cost+1) := by
    apply of_power;exact ⟨C,d,fun g=>by
      have q:=h g
      change (u g).val.1+1+((u g).val.2+1)+1+(u g).cost≤_ at q
      omega⟩
  have inSize : Bound inputBits (fun g=>FaceCost.width (u g).val) :=by
    apply (first.add (const _ 3)).weaken
    intro g
    change (u g).val.1+1+((u g).val.2+1)+1≤_
    omega
  have second := (inSize.applyP p.cap).weaken (fun g=> p.valid (u g).val)
  apply Bound.power
  let sum:=first.add second
  apply (((sum.add sum).add sum).add (const _ 12)).weaken
  intro g
  change ((u g).val.1+(u g).val.2+(p.val (u g).val).1+(p.val (u g).val).2+4)+
    ((u g).cost+p.cost (u g).val+((u g).val.1+(u g).val.2+(p.val (u g).val).1+(p.val (u g).val).2+4)+1)≤_
  have full:FaceCost.width (p.val (u g).val)=(p.val (u g).val).1+1+((p.val (u g).val).2+1)+1:=rfl
  omega

theorem exponent_pos (F : Constants) (k m cap : ℕ) : 0<(plan F k m cap).h := by
  change 0<(64*(_+1)*(_+1))^k
  positivity

end MostLikelyDelaunay.ScheduleFront
