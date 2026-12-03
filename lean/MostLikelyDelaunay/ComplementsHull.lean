-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullHardnessLabels
import MostLikelyDelaunay.HullHardnessBoundary

namespace MostLikelyDelaunay.ComplementsHull
open WordMachine HardnessCore ClassicalSubsetSum
open HullSpec HullHardnessWords HullHardnessMachine HullHardness

private theorem mono {a A e E n : ℕ} (ha : a≤A) (he : e≤E) : a*(n+1)^e≤A*(n+1)^E :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos n) he)

abbrev hullAsk : Machine := ask preparation.tm

abbrev hullTell : Machine := tell

theorem hull_one_call_reduction : ∃ A b : ℕ,∀ w : Word,
    (execute hullAsk w []).val.length+(execute hullAsk w []).cost≤A*(w.length+1)^b ∧
    (∀ r,(execute hullTell w r).val.length+(execute hullTell w r).cost≤A*(w.length+r.length+1)^b) ∧
    (∃ r,HullLabelSearch (execute hullAsk w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    (∃ r,HullBoundarySearch (execute hullAsk w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    (∀ r,HullLabelSearch (execute hullAsk w []).val r →
      (w∈SubsetSum ↔ (execute hullTell w r).val.headD false=true)) ∧
    (∀ r,HullBoundarySearch (execute hullAsk w []).val r →
      (w∈SubsetSum ↔ (execute hullTell w r).val.headD false=true)) := by
  let P:=preparation
  obtain ⟨Ca,da,askCost⟩:=WordMachine.cost (ask P.tm)
  obtain ⟨Ct,dt,tellCost⟩:=WordMachine.cost tell
  refine ⟨2*(Ca+1)^2+Ca+Ct,2*da+da+dt,fun w=>⟨?_,fun r=>?_,?_,?_,fun r ok=>⟨fun hw=>?_,tell_sound⟩,
    fun r ok=>⟨fun hw=>?_,tell_sound⟩⟩⟩
  · have h:=askCost w []
    rw [List.length_nil,Nat.add_zero] at h
    exact h.trans (mono (by omega) (by omega))
  · exact (tellCost w r).trans (mono (by omega) (by omega))
  · obtain ⟨ss,e,valid⟩:=ask_valid P w
    obtain ⟨r,ok,short⟩:=label_reply valid
    refine ⟨r,by rw [e];exact ok,(reply_bound (C:=Ca) (d:=da) short ?_).trans (mono (by omega) (by omega))⟩
    have h:=askCost w []
    rw [List.length_nil,Nat.add_zero,e] at h
    omega
  · obtain ⟨ss,e,valid⟩:=ask_valid P w
    obtain ⟨r,ok,short⟩:=boundary_reply valid
    refine ⟨r,by rw [e];exact ok,(reply_bound (C:=Ca) (d:=da) short ?_).trans (mono (by omega) (by omega))⟩
    have h:=askCost w []
    rw [List.length_nil,Nat.add_zero,e] at h
    omega
  · obtain ⟨T,a,e,v,y,q⟩:=ask_yes P hw
    rw [q] at ok
    obtain ⟨ss,ls,dq,-,dr,-,mode⟩:=ok
    have same:=Option.some.inj ((decodeQuery_query _).symm.trans dq)
    subst same
    have spec:=P.spec a T (by have:=v.2.2;have:=v.2.1;cases a <;> simp_all)
    have n : 2*a.length+3≤(P.inst a T).sites.length := by rw [sites_length,spec.items];omega
    have d:=HullHardnessLabels.labelModesDecode a T (P.inst a T) v spec _ mode
    rw [setCandidates_labelSet n] at d
    rw [tell_checkWeight e v dr]
    exact d.2 y
  · obtain ⟨T,a,e,v,y,q⟩:=ask_yes P hw
    rw [q] at ok
    obtain ⟨ss,xs,dq,-,dr,mode⟩:=ok
    have same:=Option.some.inj ((decodeQuery_query _).symm.trans dq)
    subst same
    have spec:=P.spec a T (by have:=v.2.2;have:=v.2.1;cases a <;> simp_all)
    have d:=HullHardnessBoundary.boundaryModesDecode a T (P.inst a T) v spec _ mode
    rw [loopCandidates_loop] at d
    rw [tell_checkWeight e v dr]
    exact d.2 y

theorem one_calls : SubsetSumOneCall HullLabelSearch ∧ SubsetSumOneCall HullBoundarySearch := by
  obtain ⟨A,b,H⟩:=hull_one_call_reduction
  exact ⟨⟨hullAsk,hullTell,A,b,fun w=>⟨(H w).2.2.1,(H w).2.2.2.2.1⟩⟩,
    ⟨hullAsk,hullTell,A,b,fun w=>⟨(H w).2.2.2.1,(H w).2.2.2.2.2⟩⟩⟩

theorem hull_mode_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    SearchHard HullLabelSearch ∧ SearchHard HullBoundarySearch :=
  ⟨compose hard one_calls.1,compose hard one_calls.2⟩

end MostLikelyDelaunay.ComplementsHull
