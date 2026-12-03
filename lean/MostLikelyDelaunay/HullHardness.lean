-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullHardnessMachine
import MostLikelyDelaunay.HullPrepare
import MostLikelyDelaunay.HullProbeMass
import MostLikelyDelaunay.HullShifts
import MostLikelyDelaunay.HullShiftsBisect
import MostLikelyDelaunay.ClassicalHypotheses

namespace MostLikelyDelaunay.HullHardness
open WordMachine LayoutCode HardnessCore ClassicalSubsetSum
open HullSpec HullHardnessWords HullHardnessMachine HullPrepareMachine

structure PreparationMachine where
  inst : List ℕ → ℕ → HullInstance
  tm : Machine
  run : ∀ a T,(execute tm (enc (input a T)) []).val=queryWord (inst a T).sites
  spec : ∀ a T,0<a.length → HullInstanceSpec a T (inst a T)

def LabelModesDecode : Prop :=
  ∀ (a : List ℕ) (T : ℕ) (I : HullInstance),(⟨a,T⟩ : Instance).Valid → HullInstanceSpec a T I →
    ∀ L : Finset (Fin I.sites.length),LabelMode I.sites L →
      (HullLabelDecoder.checkWeight (fun i : Fin a.length=>a[i]) T (setCandidates a.length L)=true ↔
        ∃ S : Finset (Fin a.length),HullDecoding.weight (fun i=>a[i]) S=T)

def BoundaryModesDecode : Prop :=
  ∀ (a : List ℕ) (T : ℕ) (I : HullInstance),(⟨a,T⟩ : Instance).Valid → HullInstanceSpec a T I →
    ∀ h : Loop I.sites.length,BoundaryMode I.sites h →
      (HullLabelDecoder.checkWeight (fun i : Fin a.length=>a[i]) T (loopCandidates a.length h)=true ↔
        ∃ S : Finset (Fin a.length),HullDecoding.weight (fun i=>a[i]) S=T)

def SubsetSumOneCall (R : Relation) : Prop :=
  ∃ (ask tell : Machine) (A b : ℕ),∀ w : Word,
    (∃ r,R (execute ask w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    ∀ r,R (execute ask w []).val r → (w∈SubsetSum ↔ (execute tell w r).val.headD false=true)

private theorem mono {a A e E n : ℕ} (ha : a≤A) (he : e≤E) : a*(n+1)^e≤A*(n+1)^E :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos n) he)

private theorem after {u v C d A b : ℕ} (hu : u≤C*(v+1)^d) : A*(u+1)^b≤A*(C+1)^b*(v+1)^(d*b) := by
  have one : 1≤(v+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos v)
  have h : u+1≤(C+1)*(v+1)^d := by rw [Nat.add_mul,Nat.one_mul];omega
  calc A*(u+1)^b≤A*((C+1)*(v+1)^d)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _=A*(C+1)^b*(v+1)^(d*b) := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

theorem compose {R : Relation} (hard : ClassicalHypotheses.SubsetSumHard)
    (red : SubsetSumOneCall R) : SearchHard R := by
  intro L member
  obtain ⟨f,decides⟩:=hard L member
  obtain ⟨ask,tell,A,b,red⟩:=red
  obtain ⟨Ca,da,askCost⟩:=WordMachine.cost (Compose.machine f ask)
  obtain ⟨Ct,dt,tellCost⟩:=WordMachine.cost (Compose.machine f tell)
  obtain ⟨Cm,dm,mapCost⟩:=WordMachine.cost f
  refine ⟨Compose.machine f ask,Compose.machine f tell,
    Ca+A*(Cm+1)^b+Ct,da+dm*b+dt,fun x=>⟨?_,?_,fun r ok=>⟨?_,?_⟩⟩⟩
  · have h:=askCost x []
    rw [List.length_nil,Nat.add_zero] at h
    exact h.trans (mono (by omega) (by omega))
  · obtain ⟨r,ok,short⟩:=(red (execute f x []).val).1
    refine ⟨r,by rw [Compose.exact_result];exact ok,?_⟩
    have h:=mapCost x []
    rw [List.length_nil,Nat.add_zero] at h
    have w : (execute f x []).val.length≤Cm*(x.length+1)^dm := by omega
    exact (short.trans (after w)).trans (mono (by omega) (by omega))
  · rw [Compose.exact_result] at ok
    rw [decides x,Compose.exact_result]
    exact (red (execute f x []).val).2 r ok
  · exact (tellCost x r).trans (mono (by omega) (by omega))

private theorem square_bound {X C d n : ℕ} (h : X≤C*(n+1)^d) :
    2*(X*(X+1)+1)≤2*(C+1)^2*(n+1)^(2*d) := by
  have one : 1≤(n+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h1 : X+1≤(C+1)*(n+1)^d := by rw [Nat.add_mul,Nat.one_mul];omega
  have h2 : X*(X+1)+1≤(X+1)*(X+1) := by nlinarith
  calc 2*(X*(X+1)+1)≤2*((X+1)*(X+1)) := by omega
    _≤2*(((C+1)*(n+1)^d)*((C+1)*(n+1)^d)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h1)
    _=2*(C+1)^2*(n+1)^(2*d) := by ring

theorem label_reply {ss : List Site} (valid : ValidQuery ss) :
    ∃ r,HullLabelSearch (queryWord ss) r ∧ r.length≤2*((queryWord ss).length*((queryWord ss).length+1)+1) := by
  obtain ⟨L,hL⟩:=labelMode_exists ss
  refine ⟨Words.encode (listOf L),⟨ss,listOf L,decodeQuery_query ss,valid,decodeReply_encode _,
    listOf_lt L,by rw [labelSet_listOf];exact hL⟩,?_⟩
  have b:=encode_length_bound (listOf L) ss.length (fun v hv=>(listOf_lt L v hv).le)
  have l1:=listOf_length L
  have l2:=length_le_query ss
  have m1 : (listOf L).length*(ss.length+1)≤(queryWord ss).length*((queryWord ss).length+1) :=
    Nat.mul_le_mul (l1.trans l2) (by omega)
  omega

theorem boundary_reply {ss : List Site} (valid : ValidQuery ss) :
    ∃ r,HullBoundarySearch (queryWord ss) r ∧ r.length≤2*((queryWord ss).length*((queryWord ss).length+1)+1) := by
  obtain ⟨xs,len,hx⟩:=boundaryMode_exists ss
  refine ⟨Words.encode (xs.map Fin.val),⟨ss,xs,decodeQuery_query ss,valid,decodeReply_encode _,hx⟩,?_⟩
  have b:=encode_length_bound (xs.map Fin.val) ss.length (fun v hv=>by
    obtain ⟨j,-,rfl⟩:=List.mem_map.1 hv
    exact j.isLt.le)
  rw [List.length_map] at b
  have l2:=length_le_query ss
  have m1 : xs.length*(ss.length+1)≤(queryWord ss).length*((queryWord ss).length+1) :=
    Nat.mul_le_mul (len.trans l2) (by omega)
  omega

theorem valid_nil : ValidQuery [] := fun _ h=>absurd h List.not_mem_nil

theorem ask_valid (P : PreparationMachine) (w : Word) :
    ∃ ss,(execute (ask P.tm) w []).val=queryWord ss ∧ ValidQuery ss := by
  by_cases hp : ∃ T x rest,Words.parse w=some (T::x::rest)
  · obtain ⟨T,x,rest,h⟩:=hp
    exact ⟨_,(ask_parse P.tm h).trans (P.run _ _),sites_valid (P.spec (x::rest) T (Nat.succ_pos _))⟩
  · exact ⟨[],ask_bad P.tm hp,valid_nil⟩

theorem ask_yes (P : PreparationMachine) {w : Word} (hw : w∈SubsetSum) :
    ∃ T a,Words.parse w=some (T::a) ∧ (⟨a,T⟩ : Instance).Valid ∧ (⟨a,T⟩ : Instance).Yes ∧
      (execute (ask P.tm) w []).val=queryWord (P.inst a T).sites := by
  obtain ⟨T,a,e,v,y⟩:=(mem_iff w).1 hw
  cases a with
  | nil =>
    have h1 : T≤0 := v.2.2
    have h2 : 1≤T := v.2.1
    omega
  | cons x rest =>
    exact ⟨T,x::rest,e,v,y,(ask_parse P.tm e).trans (P.run _ _)⟩

theorem reply_bound {A X n C d : ℕ} (hA : A≤2*(X*(X+1)+1)) (hX : X≤C*(n+1)^d) :
    A≤2*(C+1)^2*(n+1)^(2*d) :=
  hA.trans (square_bound hX)

theorem labels_one_call (P : PreparationMachine) (D : LabelModesDecode) :
    SubsetSumOneCall HullLabelSearch := by
  obtain ⟨Ca,da,askCost⟩:=WordMachine.cost (ask P.tm)
  refine ⟨ask P.tm,tell,2*(Ca+1)^2,2*da,fun w=>⟨?_,fun r ok=>⟨fun hw=>?_,tell_sound⟩⟩⟩
  · obtain ⟨ss,e,valid⟩:=ask_valid P w
    obtain ⟨r,ok,short⟩:=label_reply valid
    refine ⟨r,by rw [e];exact ok,reply_bound short ?_⟩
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
    have d:=D a T (P.inst a T) v spec _ mode
    rw [setCandidates_labelSet n] at d
    rw [tell_checkWeight e v dr]
    exact d.2 y

theorem boundary_one_call (P : PreparationMachine) (D : BoundaryModesDecode) :
    SubsetSumOneCall HullBoundarySearch := by
  obtain ⟨Ca,da,askCost⟩:=WordMachine.cost (ask P.tm)
  refine ⟨ask P.tm,tell,2*(Ca+1)^2,2*da,fun w=>⟨?_,fun r ok=>⟨fun hw=>?_,tell_sound⟩⟩⟩
  · obtain ⟨ss,e,valid⟩:=ask_valid P w
    obtain ⟨r,ok,short⟩:=boundary_reply valid
    refine ⟨r,by rw [e];exact ok,reply_bound short ?_⟩
    have h:=askCost w []
    rw [List.length_nil,Nat.add_zero,e] at h
    omega
  · obtain ⟨T,a,e,v,y,q⟩:=ask_yes P hw
    rw [q] at ok
    obtain ⟨ss,xs,dq,-,dr,mode⟩:=ok
    have same:=Option.some.inj ((decodeQuery_query _).symm.trans dq)
    subst same
    have spec:=P.spec a T (by have:=v.2.2;have:=v.2.1;cases a <;> simp_all)
    have d:=D a T (P.inst a T) v spec _ mode
    rw [loopCandidates_loop] at d
    rw [tell_checkWeight e v dr]
    exact d.2 y

theorem hull_labels_hard (P : PreparationMachine) (D : LabelModesDecode)
    (hard : ClassicalHypotheses.SubsetSumHard) : SearchHard HullLabelSearch :=
  compose hard (labels_one_call P D)

theorem hull_boundary_hard (P : PreparationMachine) (D : BoundaryModesDecode)
    (hard : ClassicalHypotheses.SubsetSumHard) : SearchHard HullBoundarySearch :=
  compose hard (boundary_one_call P D)

def preparation : PreparationMachine where
  inst:=HullPreparation HullPrepareTargets.probeOf HullPrepareTargets.shiftsOf
  tm:=((prepareOp HullProbeMass.probeOp HullShifts.shiftsOp
    HullShiftsBisect.itemScaleOp).comp sitesOp).tm
  run a T:=by
    rw [((prepareOp HullProbeMass.probeOp HullShifts.shiftsOp
      HullShiftsBisect.itemScaleOp).comp sitesOp).run]
    change enc (sitesOp.val ((prepareOp HullProbeMass.probeOp HullShifts.shiftsOp
      HullShiftsBisect.itemScaleOp).val (input a T)))=_
    rw [prepareOp_val _ _ _ HullProbeMass.probeOp_val HullShifts.shiftsOp_shifts
      HullShiftsBisect.itemScaleOp_val,sitesOp_val]
    rfl
  spec a T h:=HullPrepareSpec.prepare_spec a T h

theorem hull_label_search_np_hard_of_modes (D : LabelModesDecode)
    (hard : ClassicalHypotheses.SubsetSumHard) : SearchHard HullLabelSearch :=
  hull_labels_hard preparation D hard

theorem hull_cyclic_order_search_np_hard_of_modes (D : BoundaryModesDecode)
    (hard : ClassicalHypotheses.SubsetSumHard) : SearchHard HullBoundarySearch :=
  hull_boundary_hard preparation D hard

end MostLikelyDelaunay.HullHardness
