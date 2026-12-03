-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SamplerLoop

namespace MostLikelyDelaunay.HullMachineFold
open WordMachine LayoutCode RationalMachine SamplerLoop FaceCost
open RationalClearanceBits
open CompileLists (pack pack_append)
open CompilePair (pairWord join_ok)

variable {α β : Type} [Rep α] [Rep β]

def foldOp (p : Op (α×β) α) (W : P)
    (small : ∀ (v : α) (pre rest : List β),
      (enc (pre.foldl (fun a b=>p.val (a,b)) v,rest)).length ≤
        W.atN ((enc (v,pre++rest)).length+(pre++rest).length)) :
    Op (α×List β) α where
  val x:=x.2.foldl (fun a b=>p.val (a,b)) x.1
  tm:=Fold.machine (ForestWalkCore.feed CompilePair.join p.tm) W
  run x:=by
    obtain ⟨v,xs⟩:=x
    exact Fold.exact_fold enc enc (fun a b=>p.val (a,b)) _ W
      (fun a b=>by rw [ForestWalkCore.fed,join_ok];exact p.run (a,b)) v xs
      (fun pre rest h=>by subst h;exact small v pre rest)

theorem pack_cons (x : β) (xs : List β) :
    (pack enc (x::xs)).length=2*(enc x).length+1+(pack enc xs).length := by
  rw [show x::xs=[x]++xs from rfl,pack_append,List.length_append]
  simp [CompileLists.pack,Bootstrap.record_size]

theorem list_len (xs ys : List β) :
    (enc (xs++ys)).length=(enc xs).length+(enc ys).length := by
  change (pack enc (xs++ys)).length=(pack enc xs).length+(pack enc ys).length
  rw [pack_append,List.length_append]

theorem item_le {x : β} {xs : List β} (h : x∈xs) : (enc x).length≤(enc xs).length := by
  change _≤(pack enc xs).length
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rw [pack_cons]
    rcases List.mem_cons.mp h with rfl|t
    · omega
    · have := ih t;omega

theorem length_le_enc (xs : List β) : xs.length≤(enc xs).length := by
  change _≤(pack enc xs).length
  induction xs with
  | nil=>simp
  | cons y ys ih=>rw [pack_cons,List.length_cons];omega

def addStep : Op (ℚ×ℚ) ℚ := add fst snd

theorem fold_sum (xs : List ℚ) (v : ℚ) :
    xs.foldl (fun a b=>addStep.val (a,b)) v=v+xs.sum := by
  induction xs generalizing v with
  | nil=>simp
  | cons x xs ih=>
    rw [List.foldl_cons,ih,List.sum_cons]
    change v+x+xs.sum=_
    ring

theorem sum_bits (pre : List ℚ) {v : ℚ} {b : ℕ} (hv : bounded v b) :
    bounded (v+pre.sum) (b+(enc pre).length) := by
  induction pre generalizing v b with
  | nil=>
    have e : (enc ([]:List ℚ)).length=0 := rfl
    simpa [e] using hv
  | cons x xs ih=>
    have step:=ih (plus hv (bounded_enc x))
    rw [show v+(x::xs).sum=(v+x)+xs.sum by rw [List.sum_cons];ring]
    apply step.trans (Nat.pow_le_pow_right (by decide) _)
    change b+(enc x).length+1+(pack enc xs).length≤b+(pack enc (x::xs)).length
    rw [pack_cons];omega

private def sumW : P := .plus (.times (.k 10) .var) (.k 17)

private theorem sum_small (v : ℚ) (pre rest : List ℚ) :
    (enc (pre.foldl (fun a b=>addStep.val (a,b)) v,rest)).length ≤
      sumW.atN ((enc (v,pre++rest)).length+(pre++rest).length) := by
  rw [fold_sum]
  have hb:=enc_bounded (sum_bits pre (bounded_enc v))
  have e1:=len_pair (v+pre.sum) rest
  have e2:=len_pair v (pre++rest)
  have e3:=list_len pre rest
  simp only [sumW,P.atN]
  omega

def sumQ : Op (List ℚ) ℚ :=
  let c:=((konst (0:ℚ)).pair var).comp (foldOp addStep sumW sum_small)
  ⟨List.sum,c.tm,fun xs=>by
    rw [c.run]
    exact congrArg enc ((fold_sum xs 0).trans (zero_add _))⟩

theorem sumQ_val (xs : List ℚ) : sumQ.val xs=xs.sum := rfl

def sumWith {γ : Type} [Rep γ] (f : Op (γ×β) ℚ) : Op (γ×List β) ℚ := f.mapE.comp sumQ

theorem sumWith_val {γ : Type} [Rep γ] (f : Op (γ×β) ℚ) (e : γ) (xs : List β) :
    (sumWith f).val (e,xs)=(xs.map fun x=>f.val (e,x)).sum := rfl

theorem pow_bits {x : ℚ} {b : ℕ} (h : bounded x b) (i : ℕ) : bounded (x^i) (i*b) := by
  induction i with
  | zero=>
    simp only [pow_zero,Nat.zero_mul]
    unfold bounded RationalClearance.height;decide
  | succ i ih=>rw [pow_succ,Nat.succ_mul];exact times_bound ih h

private def powInit : Op (ℚ×ℕ) (ℚ×ℚ) := fst.pair (konst 1)
private def powStep : Op (ℚ×ℚ) (ℚ×ℚ) := fst.pair (mul snd fst)
private def powW : P := .times (.k 6) (.times (.plus .var (.k 2)) (.plus .var (.k 2)))

private theorem pow_small (p : ℚ×ℕ) (i : ℕ) (hi : i≤p.2) :
    (enc (p.1,p.1^i)).length≤powW.atN ((enc (powInit.val p)).length+p.2) := by
  have hb:=enc_bounded (pow_bits (bounded_enc p.1) i)
  have e1:=len_pair p.1 (p.1^i)
  have e2:=len_pair p.1 (1:ℚ)
  change (enc (p.1,p.1^i)).length≤powW.atN ((enc (p.1,(1:ℚ))).length+p.2)
  simp only [powW,P.atN]
  set M:=(enc (p.1,(1:ℚ))).length+p.2
  have hx : (enc p.1).length≤M := by omega
  have hm : i*(enc p.1).length≤M*M := Nat.mul_le_mul (by omega) hx
  nlinarith

def powQ : Op (ℚ×ℕ) ℚ :=
  let run:=loop powInit snd powStep (fun p i=>(p.1,p.1^i)) powW
    (fun p=>by change (p.1,p.1^0)=(p.1,1);rw [pow_zero])
    (fun p i _=>by change (p.1,p.1^i*p.1)=(p.1,p.1^(i+1));rw [pow_succ])
    (fun p i h=>pow_small p i h)
  run.R

theorem powQ_val (x : ℚ) (n : ℕ) : powQ.val (x,n)=x^n := rfl

end MostLikelyDelaunay.HullMachineFold
