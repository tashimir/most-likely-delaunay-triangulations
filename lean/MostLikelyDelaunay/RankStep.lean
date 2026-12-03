-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutRanks

set_option linter.unusedSimpArgs false

namespace MostLikelyDelaunay.RankStep
open WordMachine BuildCircuit LayoutRanks GridInsertion
open CompilePair (pairWord)
open CompileUnary (tally flag)
open CompileLists (pack)
open CompileStructural (prod)
open Fold (call invoke)

def alter (newKey key anchor old : Wire) : Wire :=
  let cmp:Wire:=⟨fun w=>(execute CompileUnary.compareMachine (old.val w) (anchor.val w)).val,
    call old.machine anchor.machine CompileUnary.compareMachine,fun w=>by rw [invoke,old.correct,anchor.correct]⟩
  key.test newKey (succ anchor) (cmp.test (K [true]) old (succ old))

private theorem alter_ok (z v a b : ℕ) (Z V A B : Wire) (w : Word)
    (hz : Z.val w=tally z) (hv : V.val w=tally v) (ha : A.val w=tally a) (hb : B.val w=tally b) :
    (alter Z V A B).val w=tally (if v=z then a+1 else insertAfter a b) := by
  simp only [alter,val_test,hz,hv,ha,hb,CompileUnary.compare_exact,inj.eq_iff,succ,K,flag]
  by_cases eq:v=z <;> by_cases le:b≤a <;> simp [eq,le,insertAfter,not_lt.mpr,show (a<b ↔ ¬b≤a) from lt_iff_not_ge,tally,List.replicate_succ]

def info (s : State ℕ) (p : Step ℕ) := row (p.vertex,s.x p.left,s.y p.right,s.time)
private def perRow : Wire :=
  let v:=input.R.L
  let z:=input.L.L
  let t:=input.L.R
  let old:=input.R.R
  v.pair ((alter z v t.L old.L).pair ((alter z v t.R.L old.R.L).pair (v.test z t.R.R old.R.R)))

private theorem per (s : State ℕ) (p : Step ℕ) (v : ℕ) :
    (execute perRow.machine (pairWord (info s p) (row (keyed s v))) []).val=row (keyed (s.grow p) v) := by
  let w:=pairWord (info s p) (row (keyed s v))
  have extractL : input.L.val w=info s p := proj true _ _
  have extractR : input.R.val w=row (keyed s v) := proj false _ _
  have xx:=(alter_ok p.vertex v (s.x p.left) (s.x v) input.L.L input.R.L input.L.R.L input.R.R.L w
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks]))
  have yy:=(alter_ok p.vertex v (s.y p.right) (s.y v) input.L.L input.R.L input.L.R.R.L input.R.R.R.L w
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks])
    (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,info,row,tri,prod,keyed,ranks]))
  change (execute perRow.machine w []).val=_
  rw [perRow.correct,perRow,val_pair,val_pair,xx,val_pair,yy,val_test]
  simp only [Wire.L,Wire.R,val_side,val_input,w,proj,Bool.false_eq_true,ite_false,ite_true,info,row,tri,
    prod,keyed,ranks,State.grow,place,inj.eq_iff]
  split <;> rfl

private def anchor (p : Wire) := (p.pair input.L.R).apply (CutLookup.machine (tri (0,0,0)))
private def infoW := input.R.L.pair ((anchor input.R.R.L).L.pair (((anchor input.R.R.R).R.L).pair input.L.L))
private def next := (succ input.L.L).pair ((infoW.pair input.L.R).apply (MapEnv.machine perRow.machine))
def machine := MapEnv.feed CompilePair.join next.machine

theorem advance (active : List ℕ) (s : State ℕ) (p : Step ℕ) (left : p.left∈active) (right : p.right∈active) :
    (execute machine (tape active s) (instr p)).val=tape active (s.grow p) := by
  let w:=pairWord (tape active s) (instr p)
  have found (pW : Wire) (v : ℕ) (hv:v∈active) (query:pW.val w=tally v) : (anchor pW).val w=tri (ranks s v) := by
    rw [anchor,val_apply,val_pair,query]
    simp only [Wire.L,Wire.R,val_side,val_input,w,tape,proj,Bool.false_eq_true,ite_false,ite_true]
    exact CutLookup.exact_some tally inj tri v (active.map (keyed s)) _ (lookup s active v hv) _
  have x:=found input.R.R.L p.left left (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,instr,tri,prod])
  have y:=found input.R.R.R p.right right (by simp [w,Wire.L,Wire.R,val_side,val_input,proj,instr,tri,prod])
  have ctx : infoW.val w=info s p := by
    simp only [infoW,val_pair,Wire.L,Wire.R,val_side] at x y ⊢
    rw [x,y]
    simp only [val_input,w,tape,instr,tri,prod,proj,Bool.false_eq_true,ite_false,ite_true,info,row,ranks]
  rw [machine,MapEnv.feed_ok,CompilePair.join_ok]
  change (execute next.machine w []).val=_
  rw [next.correct,next,val_pair,val_apply,val_pair,ctx]
  have table : input.L.R.val w=pack row (active.map (keyed s)) := by
    simp only [w,tape,Wire.L,Wire.R,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false]
  rw [table]
  have scan:=(MapEnv.exact_map (fun (_:Unit)=>info s p) (fun v=>row (keyed s v))
    (fun v=>row (keyed (s.grow p) v)) (fun _ v=>v) perRow.machine (fun _ v=>per s p v) () active)
  have mapped (t : State ℕ) : pack row (active.map (keyed t))=pack (fun v=>row (keyed t v)) active := by
    simp [pack,List.flatMap_map,Function.comp_def]
  rw [mapped,scan]
  rw [show active.map (fun v=>v)=active from List.map_id active]
  change pairWord (true::part true (part true w)) _=pairWord (tally (s.time+1)) _
  rw [←mapped]
  simp only [w,tape,proj,ite_true,tally,List.replicate_succ]

end MostLikelyDelaunay.RankStep
