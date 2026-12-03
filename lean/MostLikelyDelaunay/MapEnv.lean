-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.FoldReverse

namespace MostLikelyDelaunay.MapEnv
open WordMachine Fold CompilePair CompileStructural CompileLists
open FaceCost (P powP powP_at Width Code)
open EmptyMachine (fixed fixed_ok flip flip_run)

def feed (p q : Machine) := KeepLeft.machine p (thenDo (fixed []) (flip q))
theorem feed_ok (p q : Machine) (x r : Word) :
    (execute (feed p q) x r).val=(execute q (execute p x r).val []).val := by
  rw [feed,thenDo,KeepLeft.exact_result,Compose.exact_result,fixed_ok,flip_run]

def envM := thenDo (side true) (side true)
def stored := thenDo (side true) (side false)
def prepare := call (call (side true) (fixed []) join) (side false) join
def action (p : Machine) := feed join (call envM
    (call (thenDo (call envM (side false) join) p) stored join) join)

def acc (a : Encoding α) (c : Encoding γ) : Encoding (α×List γ) := prod a (pack c)
def add (f : α→β→γ) (v : α×List γ) (x : β) := (v.1,f v.1 x::v.2)

theorem acts (a : Encoding α) (b : Encoding β) (c : Encoding γ) (f : α→β→γ) (p : Machine)
    (h : ∀ e x,(execute p (pairWord (a e) (b x)) []).val=c (f e x)) (v : α×List γ) (x : β) :
    (execute (action p) (acc a c v) (b x)).val=acc a c (add f v x) := by
  simp only [action,feed_ok,invoke,join_ok,thenDo,Compose.exact_result,envM,stored,
    acc,prod,halves,Bool.false_eq_true,ite_false,ite_true,h,add]
  rfl

def width (p : Machine) : P := .times (.k 16) (.times (.plus .var (.k 2))
  (.plus (powP (.plus (.times (.k 3) .var) (.k 4)) p.exponent) (.k 2)))

private theorem joined (a : Encoding α) (c : Encoding γ) (e : α) (xs : List γ) (b : Encoding β) (ys : List β) :
    (state (acc a c) b (e,xs) ys).length=4*(a e).length+2*(pack c xs).length+(pack b ys).length+3 := by
  simp only [state,acc,prod,pairWord,List.length_append,Bootstrap.record_size];omega

private theorem fold_add (f : α→β→γ) (e : α) (xs : List β) (zs : List γ) :
    xs.foldl (add f) (e,zs)=(e,(xs.map (f e)).reverse++zs) := by
  induction xs generalizing zs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.foldl_cons,add,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append];exact ih _

private theorem item_le (b : Encoding β) (xs : List β) (x : β) (hx : x∈xs) :
    (b x).length≤(pack b xs).length := by
  induction xs with
  | nil=>simp at hx
  | cons x0 xs ih=>
    change _≤(TMRegisterScan.record (b x0)++pack b xs).length
    rw [List.length_append,Bootstrap.record_size]
    rcases List.mem_cons.mp hx with h|h
    · subst x0;omega
    · have:=ih h;omega

private theorem encoded_bound (c : Encoding γ) (f : β→γ) (pre : List β) (z : ℕ)
    (h : ∀ x∈pre,(c (f x)).length≤z) : (pack c (pre.map f)).length≤pre.length*(2*z+1) := by
  induction pre with
  | nil=>simp [pack]
  | cons x xs ih=>
    have a:=h x List.mem_cons_self
    have b:=ih (fun t ht=>h t (.tail _ ht))
    change (TMRegisterScan.record (c (f x))++pack c (xs.map f)).length≤_
    rw [List.length_append,Bootstrap.record_size,List.length_cons]
    calc
      _ ≤ (2*z+1)+xs.length*(2*z+1) := Nat.add_le_add (by omega) b
      _ = _ := by ring

def machine (p : Machine) := thenDo (thenDo (thenDo prepare (Fold.machine (action p) (width p)))
    (side false)) FoldReverse.machine

theorem exact_map (a : Encoding α) (b : Encoding β) (c : Encoding γ) (f : α→β→γ) (p : Machine)
    (correct : ∀ e x,(execute p (pairWord (a e) (b x)) []).val=c (f e x)) (e : α) (xs : List β) :
    (execute (machine p) (pairWord (a e) (pack b xs)) []).val=pack c (xs.map (f e)) := by
  have start : (execute prepare (pairWord (a e) (pack b xs)) []).val=state (acc a c) b (e,[]) xs := by
    simp only [prepare,invoke,halves,ite_true,Bool.false_eq_true,ite_false,fixed_ok,join_ok];rfl
  have folded:=exact_fold (acc a c) b (add f) (action p) (width p) (acts a b c f p correct) (e,[]) xs
  rw [machine,thenDo,Compose.exact_result,Compose.exact_result,Compose.exact_result,start,folded]
  · rw [fold_add,List.append_nil]
    change (execute _ (execute (side false) (pairWord (a e) (pack c (xs.map (f e)).reverse)) []).val []).val=_
    rw [halves,ite_eq_right (by decide),FoldReverse.exact_reverse,List.reverse_reverse]
  · rintro pre rest rfl
    let z:=(state (acc a c) b (e,[]) (pre++rest)).length+(pre++rest).length
    have hz : z=4*(a e).length+(pack b pre).length+(pack b rest).length+3+pre.length+rest.length := by
      dsimp only [z];rw [joined,pack_append,List.length_append,List.length_append];simp [pack];omega
    let cap:=(3*z+4)^p.exponent
    have bound (x : β) (h : x∈pre) : (c (f e x)).length≤cap := by
      rw [←correct e x]
      apply (Compose.emitted_bound p _ []).trans (Nat.pow_le_pow_left _ _)
      simp only [pairWord,List.length_append,Bootstrap.record_size,List.length_nil,Nat.add_zero]
      have:=item_le b pre x h;omega
    have total:=encoded_bound c (f e) pre cap bound
    rw [fold_add,List.append_nil,joined,FoldReverse.pack_reverse]
    simp only [width,P.atN,powP_at]
    change _≤16*((z+2)*(cap+2))
    have le : pre.length≤z:=by omega
    have aux:=Nat.mul_le_mul_right cap le
    nlinarith only [total,hz,aux,Nat.zero_le (pack b pre).length,Nat.zero_le (pack b rest).length,Nat.zero_le (a e).length,
      Nat.zero_le pre.length,Nat.zero_le rest.length,Nat.zero_le z,Nat.zero_le cap]

def native [Width α] [Width β] [Width γ] (a : Encoding α) (b : Encoding β) (c : Encoding γ)
    {f : Code (α×β) γ} (p : Native (prod a b) c f) : Native (prod a (pack b)) (pack c) (Code.mapC f) where
  machine:=machine p.machine
  correct x:=exact_map a b c (fun e y=>f.val (e,y)) p.machine (fun e y=>p.correct (e,y)) x.1 x.2

end MostLikelyDelaunay.MapEnv
