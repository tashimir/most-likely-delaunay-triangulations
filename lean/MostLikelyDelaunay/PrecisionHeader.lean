-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PrecisionMeasure
import MostLikelyDelaunay.PrecisionTolerance
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.RepeatedMachine

namespace MostLikelyDelaunay.PrecisionHeader
open WordMachine QueryWriter CompilePair CompileStructural CompileLists
open CompileRowBits (point)
open CompileUnary (tally)
open PrecisionWords PrecisionMeasure PrecisionMachine
open GridCurves FaceCost
open scoped ParamArithmetic

private def bare := (identity (pack point)).machine
private def withUnit := mk (EmptyMachine.fixed []) bare
private def contributions := Compose.machine withUnit (MapEnv.machine action)
def siteWidth := Compose.machine contributions total

theorem width_ok (ps : List Point) : (execute siteWidth (pack point ps) []).val=tally (width ps) := by
  have copy : (execute bare (pack point ps) []).val=pack point ps := (identity (pack point)).correct ps
  rw [siteWidth,Compose.exact_result,contributions,Compose.exact_result,withUnit,mk_ok,
    EmptyMachine.fixed_ok,copy]
  exact (congrArg (fun w=>(execute total w []).val)
    (MapEnv.exact_map (fun (_ : Unit)=>[]) point tally (fun _ p=>width p+1) action action_ok () ps)).trans (total_ok ps)

def siteHeader := mk (GraphScan.machine Fold.sizePass) siteWidth

theorem header_ok (ps : List Point) : (execute siteHeader (pack point ps) []).val=
    (prod tally tally) ((UnarySiteHeader.run ps).val) := by
  rw [siteHeader,mk_ok,Fold.count,width_ok,(UnarySiteHeader.measured ps).1]
  rfl

def entry (m M cap H : ℕ) (ps : List Point) := pairWord
  (pairWord (tally m) (tally M)) (pairWord (pairWord (tally cap) (tally H)) (pack point ps))

private def sx (b : Bool) := GraphScan.machine (project b)
private def cc (b : Bool) := get b (sx true)
private def bank := get false (sx false)
private def capDepth := get true (sx false)
private def nB := Compose.machine bank siteHeader
def args := mk (cc true) (mk (cc false) (mk (get true nB) (mk (get false nB) capDepth)))

theorem args_ok (m M cap H : ℕ) (ps : List Point) :
    (execute args (entry m M cap H ps) []).val=input (m,M,ps.length,width ps,cap,H) := by
  let w:=entry m M cap H ps
  have h₁ : (execute (sx true) w []).val=pairWord (tally m) (tally M) := project_ok true _ _
  have h₂ : (execute (sx false) w []).val=pairWord (pairWord (tally cap) (tally H)) (pack point ps) := project_ok false _ _
  have values : (execute nB w []).val=pairWord (tally ps.length) (tally (width ps)) := by
    rw [nB,Compose.exact_result,bank,get_ok false _ _ _ _ h₂]
    change (execute siteHeader (pack point ps) []).val=_
    rw [header_ok,(UnarySiteHeader.measured ps).1];rfl
  change (execute args w []).val=_
  simp only [args,mk_ok,cc,capDepth,get_ok _ _ _ _ _ h₁,get_ok _ _ _ _ _ h₂,
    get_ok _ _ _ _ _ values,ite_true,Bool.false_eq_true,ite_false]
  rfl

def parameters (F : SingleSchedule.Constants) := Compose.machine args (PrecisionTolerance.parameters F).machine

theorem parameters_ok (F : SingleSchedule.Constants) (e : RepeatedMachine.Early) :
    (execute (parameters F) (entry e.m (RepeatedMachine.cellCount e).val e.cap e.h e.geo.2) []).val=
    (prod signedInput signedInput) (RepeatedMachine.parameters F e).val := by
  rw [parameters,Compose.exact_result,args_ok,PrecisionTolerance.parameters_ok]
  unfold RepeatedMachine.parameters
  rw [RepeatedMachine.paramInput_eq]

end MostLikelyDelaunay.PrecisionHeader
