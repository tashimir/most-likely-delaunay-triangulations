-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CompileSelect
import MostLikelyDelaunay.CompileFirst
import MostLikelyDelaunay.RootMachine

namespace MostLikelyDelaunay.CompileCutoffResult
open WordMachine FaceCost ParamArithmetic CompileStructural CompileUnary CompileCutoff
open CompileFirst (binary run_binary maxMachine max_ok)
open CompileSelect (choose selected)
open scoped ParamArithmetic

private def predicate (lo A p q : ℕ) : Code ((ℕ×ℕ)×ℕ) Bool :=
  let l := powN (mulN (Code.constC A) Code.sndC) q
  let r := powN (Code.fstC : Code (ℕ×ℕ) ℕ) q
  Code.boolAnd (ParamCutoff.testLE (Code.constC lo) Code.sndC)
    (ParamCutoff.testLE (Code.compose l Code.fstC)
      (mulN (Code.compose r Code.fstC) (powN Code.sndC p)))

private theorem predicate_spec (lo A p q u v j : ℕ) :
    (predicate lo A p q).val ((u,v),j)=true ↔ lo≤j ∧ (A*v)^q≤u^q*j^p := by
  change (decide (lo≤j) && decide ((powN (mulN (Code.constC A) Code.sndC) q).val (u,v) ≤
    (powN (Code.fstC : Code (ℕ×ℕ) ℕ) q).val (u,v)*(powN (Code.sndC : Code ((ℕ×ℕ)×ℕ) ℕ) p).val ((u,v),j)))=true ↔ _
  simp only [powN_val,Bool.and_eq_true,decide_eq_true_eq]
  rfl

private theorem as_scan (lo A p q u v : ℕ) :
    (ParamCutoff.code lo A p q).val (u,v)=
    (ParamCutoff.scan (predicate lo A p q) (u,v) (lo+(A*v)^q)).val := by
  change (ParamCutoff.scan _ _ (lo+(powN (mulN (Code.constC A) Code.sndC) q).val (u,v))).val=_
  rw [powN_val];rfl

private theorem at_key (lo A p q u v k : ℕ) (hk : k≤lo+(A*v)^q)
    (spec : ∀ j, k≤j ↔ lo≤j ∧ (A*v)^q≤u^q*j^p) :
    (ParamCutoff.code lo A p q).val (u,v)=k := by
  rw [as_scan,ParamCutoff.scan_result _ _ k
    (fun j => (predicate_spec lo A p q u v j).trans (spec j).symm),min_eq_right hk]

private theorem failure (lo A p q u v : ℕ) (none : ∀ j, ¬(lo≤j ∧ (A*v)^q≤u^q*j^p)) :
    (ParamCutoff.code lo A p q).val (u,v)=lo+(A*v)^q := by
  have h (n) : (ParamCutoff.scan (predicate lo A p q) (u,v) n).val=n := by
    cases n with
    | zero => rfl
    | succ n =>
      have no := mt (predicate_spec lo A p q u v n).mp (none n)
      simp [ParamCutoff.scan,no]
  rw [as_scan,h]

private def rhs (q : ℕ) := power (first tally tally) q

private theorem num (A q u v : ℕ) :
    (execute (lhs A q).machine (fraction (u,v)) []).val=tally ((A*v)^q) := by
  rw [(lhs A q).correct,powN_val];rfl

private theorem den (q u v : ℕ) :
    (execute (rhs q).machine (fraction (u,v)) []).val=tally (u^q) := by
  rw [rhs,fraction,(power (first tally tally) q).correct,powN_val];rfl

private def posDen (q : ℕ) := binary (EmptyMachine.fixed (tally 1)) (rhs q).machine compareMachine
private def enough (A q : ℕ) := binary (lhs A q).machine (rhs q).machine compareMachine

def machine (lo A p q : ℕ) :=
  let base := EmptyMachine.fixed (tally lo)
  let fallback := (limit lo A q).machine
  if p=0 then choose (enough A q) base fallback else
    let quotient := binary (lhs A q).machine (rhs q).machine CompileQuotient.machine
    let root := Compose.machine quotient (RootMachine.machine p)
    choose (posDen q) (binary base root maxMachine) fallback

theorem exact (lo A p q u v : ℕ) :
    (execute (machine lo A p q) (fraction (u,v)) []).val =
    tally ((ParamCutoff.code lo A p q).val (u,v)) := by
  let a := (A*v)^q
  let d := u^q
  have enough_eq : (execute (enough A q) (fraction (u,v)) []).val=flag (decide (a≤d)) := by
    rw [enough,run_binary,num,den,compare_exact]
  by_cases hp0 : p=0
  · subst p
    rw [machine,ite_eq_left rfl,selected _ _ _ _ _ enough_eq]
    by_cases e : a≤d
    · simp only [decide_eq_true e,ite_true]
      rw [EmptyMachine.fixed_ok]
      have ae : (A*v)^q≤u^q := e
      have hk:=at_key lo A 0 q u v lo (by omega) (fun j=>by simp [ae])
      rw [hk]
    · rw [decide_eq_false e];simp only [Bool.false_eq_true,ite_false]
      rw [upper,failure lo A 0 q u v (fun j hj => e (by simpa using hj.2))]
  · have hp : 0<p := by omega
    have positive : (execute (posDen q) (fraction (u,v)) []).val=flag (decide (1≤d)) := by
      rw [posDen,run_binary,EmptyMachine.fixed_ok,den,compare_exact]
    rw [machine,ite_eq_right hp0,selected _ _ _ _ _ positive]
    by_cases hd : 1≤d
    · simp only [decide_eq_true hd,ite_true]
      let r := CompileQuotient.chunks d a a
      let k := RootMachine.root p hp r
      have hr : r≤a := (CompileQuotient.chunks_le d hd a a le_rfl a).2 (Nat.le_mul_of_pos_left a hd)
      have hk : k≤a := (RootMachine.root_le p hp r).trans hr
      have ans := at_key lo A p q u v (max lo k) (by change max lo k≤lo+a;omega)
        (fun j=>by rw [max_le_iff,RootMachine.root_le_iff,CompileQuotient.chunks_le d hd a a le_rfl])
      rw [ans,run_binary,EmptyMachine.fixed_ok,Compose.exact_result,run_binary,
        num,den,CompileQuotient.exact _ _ hd,RootMachine.exact_root _ hp]
      change (execute maxMachine (tally lo) (tally (RootMachine.root p hp (tally r).length))).val=_
      simp only [tally,List.length_replicate]
      exact max_ok lo k
    · rw [decide_eq_false hd];simp only [Bool.false_eq_true,ite_false]
      rw [upper]
      have z : u^q=0 := by change d=0;omega
      by_cases za : a=0
      · have za' : (A*v)^q=0 := za
        have hk := at_key lo A p q u v lo (by omega) (fun j=>by simp [za'])
        rw [hk,za',Nat.add_zero]
      · rw [failure lo A p q u v (fun j hj=>by rw [z,zero_mul] at hj;exact za (Nat.eq_zero_of_le_zero hj.2))]

def native (lo A p q : ℕ) : Native fraction tally (ParamCutoff.code lo A p q) :=
  ⟨machine lo A p q,fun x=>exact lo A p q x.1 x.2⟩

end MostLikelyDelaunay.CompileCutoffResult
