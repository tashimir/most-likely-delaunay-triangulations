-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.LayoutBounds

namespace MostLikelyDelaunay.LayoutTour
open LayoutCode LayoutFaces LayoutBounds CompileUnary WordMachine
open CompilePair CompileLists GridEdgeListProducer

abbrev Frame := Rotation × Arc × Arc × Bool × List Arc
abbrev Walk := Arc × Bool × List Arc

def walk (f : Arc → Arc) (start : Arc) : ℕ → Arc → Walk
  | 0,d=>(d,false,[])
  | k+1,d=>
    if f d=start then (start,true,[d]) else
      let r:=walk f start k (f d)
      (r.1,r.2.1,r.2.2++[d])

theorem reflected (f : Arc → Arc) (start : Arc) (k : ℕ) (d : Arc) :
    (walk f start k d).2.2.reverse=tour f start k d := by
  induction k generalizing d with
  | zero=>rfl
  | succ k ih=>by_cases h:f d=start <;> simp [walk,tour,h,ih]

def step (f : Op (Rotation×Arc) Arc) : Op Frame Frame :=
  let e:=fst
  let s:=snd.L
  let d:=snd.R.L
  let go:=(e.pair d).comp f
  let done:=snd.R.R.L
  let history:=(d.pair snd.R.R.R).comp cons
  let endBit := Op.test arc_inj go s (konst true) (konst false)
  let updated:=e.pair (s.pair (go.pair (endBit.pair history)))
  Op.test (by intro a b h;exact (List.cons.inj h).1) done (konst true) var updated

private theorem frozen (f : Op (Rotation×Arc) Arc) (k : ℕ) (rs : Rotation) (s d : Arc) (h : List Arc) :
    ((step f).val^[k]) (rs,s,d,true,h)=(rs,s,d,true,h) := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply'];rw [ih];rfl

theorem steps (f : Op (Rotation×Arc) Arc) (rs : Rotation) (s : Arc) (k : ℕ) (d : Arc) (h : List Arc) :
    let w:=walk (fun a=>f.val (rs,a)) s k d
    ((step f).val^[k]) (rs,s,d,false,h)=(rs,s,w.1,w.2.1,w.2.2++h) := by
  dsimp only
  induction k generalizing d h with
  | zero=>rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply]
    change ((step f).val^[k]) (rs,s,f.val (rs,d),(if f.val (rs,d)=s then true else false),d::h)=_
    by_cases eq:f.val (rs,d)=s
    · simp only [eq,ite_true,frozen,walk,List.singleton_append]
    · simp only [eq,ite_false,ih,walk,List.append_assoc,List.singleton_append]

theorem confined (f : Arc→Arc) (M : ℕ) (safe : ∀ p,Valid p M→Valid (f p) M) (s : Arc)
    (k : ℕ) (d : Arc) (ok : Valid d M) :
    Valid (walk f s k d).1 M ∧ (walk f s k d).2.2.length≤k ∧ ∀ a∈(walk f s k d).2.2,Valid a M := by
  induction k generalizing d with
  | zero=>exact ⟨ok,le_rfl,by simp [walk]⟩
  | succ k ih=>
    have next:=safe d ok
    have r:=ih (f d) next
    by_cases hit:f d=s
    · simpa [walk,hit] using (show Valid s M ∧ 1≤k+1 ∧ Valid d M from ⟨hit▸next,by omega,ok⟩)
    · simp only [walk,hit,ite_false,List.length_append,List.length_singleton]
      exact ⟨r.1,by omega,fun a ha=>by
        rcases List.mem_append.mp ha with left|right
        · exact r.2.2 a left
        · have ea : a=d:=List.mem_singleton.mp right
          exact ea ▸ ok⟩

private def cap : FaceCost.P := .times (.k 24) (FaceCost.powP (.plus .var (.k 2)) 2)

private theorem bound (f : Op (Rotation×Arc) Arc) (rs : Rotation) (s : Arc)
    (safe : ∀ M,OuterBound rs M→∀ p,Valid p M→Valid (f.val (rs,p)) M)
    (fuel i : ℕ) (hi : i≤fuel) :
    let init : Frame := (rs,s,s,false,[])
    (enc (((step f).val^[i]) init)).length ≤ cap.atN ((enc init).length+fuel) := by
  dsimp only
  rw [steps,List.append_nil]
  let z:=(enc (rs,s,s,false,([] : List Arc))).length+fuel
  have init : z=2*(enc rs).length+4*(enc s).length+fuel+6 := by
    change (pairWord (enc rs) (pairWord (enc s) (pairWord (enc s) (pairWord [false] [])))).length+_=_
    simp only [pair_size,List.length_cons,List.length_nil];omega
  have bits:=arc_size s
  have valid : Valid s z := by constructor <;> omega
  have sizeRS : OuterBound rs z:=fun r hr a ha=>(labels rs r hr a ha).trans (by omega)
  let w:=walk (fun d=>f.val (rs,d)) s i s
  have ok:=confined (fun d=>f.val (rs,d)) z (safe z sizeRS) s i s valid
  change (Valid w.1 z ∧ (w.2.2.length ≤ i) ∧ (∀ a ∈ w.2.2, Valid a z)) at ok
  have sizeValid (a : Arc) (h : Valid a z) : (enc a).length≤3*z+1 := by
    rw [arc_size]
    obtain ⟨x,y⟩:=h
    omega
  have last:=sizeValid w.1 ok.1
  have bank : (pack enc w.2.2).length≤fuel*(2*(3*z+1)+1) :=
    (pack_bound enc w.2.2 (3*z+1) (fun a ha=>sizeValid a (ok.2.2 a ha))).trans
      (Nat.mul_le_mul_right _ (ok.2.1.trans hi))
  change (pairWord (enc rs) (pairWord (enc s) (pairWord (enc w.1) (pairWord [w.2.1] (pack enc w.2.2))))).length≤24*(z+2)^2
  simp only [pair_size,List.length_cons,List.length_nil]
  have mul:=Nat.mul_le_mul_right (2*(3*z+1)+1) (show fuel≤z by omega)
  nlinarith only [bank,mul,last,init,Nat.zero_le fuel,Nat.zero_le (enc s).length,Nat.zero_le z,Nat.zero_le (z^2)]

private def initial : Op (Rotation×Arc) Frame := fst.pair (snd.pair (snd.pair ((konst false).pair (konst []))))

private abbrev Input := (Rotation×Arc)×ℕ
private def read : Op Input Frame := fst.comp initial
private def ticks : Op Input ℕ := snd

def run (f : Op (Rotation×Arc) Arc) (safe : ∀ rs M,OuterBound rs M→∀ p,Valid p M→Valid (f.val (rs,p)) M) :
    Op ((Rotation×Arc)×ℕ) (List Arc) where
  val x:=tour (fun p=>f.val (x.1.1,p)) x.1.2 x.2 x.1.2
  tm:=Fold.thenDo (Fold.call read.tm ticks.tm
    (Iterate.machine (step f).tm cap)) ((snd.R.R.R.comp rev : Op Frame (List Arc)).tm)
  run x:=by
    obtain ⟨⟨rs,s⟩,fuel⟩:=x
    let a:Frame:=(rs,s,s,false,[])
    have trace:=Iterate.trace (step f).tm cap (enc a) (tally fuel) (fun i=>enc (((step f).val^[i]) a)) rfl
      (fun i _=>by rw [(step f).run,Function.iterate_succ_apply'])
      (fun i hi=>by
        rw [show (tally fuel).length=fuel from List.length_replicate] at hi ⊢
        exact bound f rs s (safe rs) fuel i hi)
    rw [Fold.thenDo,Compose.exact_result,Fold.invoke,read.run,ticks.run]
    change (execute _ (execute _ (enc a) (tally fuel)).val []).val=_
    rw [trace,show (tally fuel).length=fuel from List.length_replicate,(snd.R.R.R.comp rev : Op Frame (List Arc)).run]
    change enc (((((step f).val^[fuel]) (rs,s,s,false,[])).2.2.2.2).reverse)=_
    rw [steps,List.append_nil,reflected]

end MostLikelyDelaunay.LayoutTour
