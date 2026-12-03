-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullHardnessWords
import MostLikelyDelaunay.ClassicalSubsetSumVerifier
import MostLikelyDelaunay.HullPrepareMachine
import MostLikelyDelaunay.Bits
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.Parse

namespace MostLikelyDelaunay.HullHardnessMachine
open WordMachine LayoutCode BinaryOps GraphScan
open HullHardnessWords HullPrepareMachine
open Fold (thenDo side halves call invoke)
open CompilePair (join join_ok)

def bnd (c : Fin 3) (a : Bool) : Fin 9 := ⟨c.val+(if a then 3 else 0),by have:=c.isLt;split <;> omega⟩

def pnd (c : Fin 3) : Fin 9 := ⟨6+c.val,by have:=c.isLt;omega⟩

def sat (c : Fin 3) : Fin 3 := ⟨min (c.val+1) 2,by omega⟩

def moveQ (q : Fin 9) (b : Bool) : Fin 9 :=
  if q.val<6 then
    (if b then pnd ⟨q.val%3,Nat.mod_lt _ (by decide)⟩ else bnd (sat ⟨q.val%3,Nat.mod_lt _ (by decide)⟩) false)
  else bnd ⟨q.val-6,by have:=q.isLt;omega⟩ true

def pass : Pass 8 where
  move q b:=(moveQ q b,none)
  finish q:=some (decide (q.val=2))

def checkTm : Machine := GraphScan.machine pass

theorem move_bnd_false (c : Fin 3) (a : Bool) : moveQ (bnd c a) false=bnd (sat c) false := by
  fin_cases c <;> cases a <;> rfl

theorem move_bnd_true (c : Fin 3) (a : Bool) : moveQ (bnd c a) true=pnd c := by
  fin_cases c <;> cases a <;> rfl

theorem move_pnd (c : Fin 3) (b : Bool) : moveQ (pnd c) b=bnd c true := by
  fin_cases c <;> cases b <;> rfl

def chk : Fin 3 → Bool → Word → Bool
  | c,a,[] => decide (c.val=2) && !a
  | c,_,false::xs => chk (sat c) false xs
  | _,_,[true] => false
  | c,_,true::_::xs => chk c true xs

theorem scan_chk (xs : Word) (c : Fin 3) (a : Bool) : scan pass (bnd c a) xs=[chk c a xs] := by
  induction xs using Words.parse.induct generalizing c a with
  | case1 => fin_cases c <;> cases a <;> rfl
  | case2 xs ih =>
    change scan pass (moveQ (bnd c a) false) xs=[chk (sat c) false xs]
    rw [move_bnd_false]
    exact ih _ _
  | case3 => fin_cases c <;> cases a <;> rfl
  | case4 b xs ih =>
    change scan pass (moveQ (moveQ (bnd c a) true) b) xs=[chk c true xs]
    rw [move_bnd_true,move_pnd]
    exact ih _ _

def tstL (c : Fin 3) (a : Bool) : List ℕ → Bool
  | [] => decide (c.val=2) && !a
  | _::ns => tstL (sat c) false ns

def tst (c : Fin 3) (a : Bool) : Option (List ℕ) → Bool
  | none => false
  | some ns => tstL c a ns

theorem chk_tst (xs : Word) (c : Fin 3) (a : Bool) : chk c a xs=tst c a (Words.parse xs) := by
  induction xs using Words.parse.induct generalizing c a with
  | case1 => rfl
  | case2 xs ih =>
    simp only [chk,Words.parse,ih]
    cases Words.parse xs <;> rfl
  | case3 => rfl
  | case4 b xs ih =>
    simp only [chk,Words.parse,ih]
    cases h:Words.parse xs with
    | none => rfl
    | some ns =>
      cases ns with
      | nil =>
        change (decide (c.val=2) && false)=false
        simp
      | cons => rfl

theorem tstL_two (ns : List ℕ) : tstL 2 false ns=true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [tstL]
    rw [show sat 2=2 by decide]
    exact ih

theorem tst_iff (o : Option (List ℕ)) :
    tst 0 false o=true ↔ ∃ T x rest,o=some (T::x::rest) := by
  rcases o with _ | _ | ⟨T,_ | ⟨x,rest⟩⟩
  · simp [tst]
  · simp [tst,tstL]
  · simp [tst,tstL,sat]
  · refine ⟨fun _=>⟨T,x,rest,rfl⟩,fun _=>?_⟩
    show tstL (sat (sat 0)) false rest=true
    rw [show sat (sat 0)=2 by decide]
    exact tstL_two rest

theorem check_val (w : Word) :
    (execute checkTm w []).val=CompileUnary.flag (tst 0 false (Words.parse w)) := by
  rw [checkTm,execute_scan,show (0:Fin 9)=bnd 0 false from rfl,scan_chk,chk_tst]
  rfl

def toInp : Op (List N) Inp := LayoutLists.tail.pair (LayoutIndex.hd (N.mk 0))

theorem toInp_val (T : ℕ) (a : List ℕ) : toInp.val ((T::a).map N.mk)=input a T := rfl

def ask (prep : Machine) : Machine :=
  CompileSelect.choose checkTm (thenDo Numerals.machine (thenDo toInp.tm prep))
    (EmptyMachine.fixed (queryWord []))

theorem ask_parse (prep : Machine) {w : Word} {T x : ℕ} {rest : List ℕ}
    (h : Words.parse w=some (T::x::rest)) :
    (execute (ask prep) w []).val=(execute prep (enc (input (x::rest) T)) []).val := by
  have c : (execute checkTm w []).val=CompileUnary.flag true := by
    rw [check_val,h,(tst_iff _).2 ⟨T,x,rest,rfl⟩]
  have r : (Words.read w).val=some (T::x::rest) := by rw [Words.read_value];exact h
  rw [ask,CompileSelect.selected _ _ _ _ true c,ite_eq_left rfl,thenDo,Compose.exact_result,
    Compose.exact_result,Parse.canonical r,toInp.run]
  rfl

theorem ask_bad (prep : Machine) {w : Word} (h : ¬∃ T x rest,Words.parse w=some (T::x::rest)) :
    (execute (ask prep) w []).val=queryWord [] := by
  have e : tst 0 false (Words.parse w)=false := by
    cases t:tst 0 false (Words.parse w) with
    | false => rfl
    | true => exact absurd ((tst_iff _).1 t) h
  have c : (execute checkTm w []).val=CompileUnary.flag false := by rw [check_val,e]
  rw [ask,CompileSelect.selected _ _ _ _ false c,ite_eq_right (by decide),EmptyMachine.fixed_ok]

def itemCount : Op (List N) ℕ := LayoutLists.tail.comp LayoutCode.length

def candLabel : Op (ℕ×ℕ) N := ((fst.add (konst 3)).add snd).comp MarkAxis.binary

def labelsOp : Op (List N×List N) (List N) :=
  ((fst.comp itemCount).pair ((fst.comp itemCount).comp LayoutFrameTools.range)).comp candLabel.mapE

def memN : Op (N×List N) Bool :=
  (((LayoutIndex.idx injectN).add (konst 1)).pair (snd.comp LayoutCode.length)).comp
    LayoutLists.le

theorem memN_val (v : N) (xs : List N) : memN.val (v,xs)=decide (v∈xs) := by
  change decide (xs.idxOf v+1≤xs.length)=_
  simp only [Nat.succ_le_iff,List.idxOf_lt_length_iff]

def bitsOp : Op (List N×List N) (List Bool) :=
  (snd.pair labelsOp).comp ((snd.pair fst).comp memN).mapE

def maskOp : Op (List N×List N) N := bitsOp.comp Bits.read

def flags (ws ls : List ℕ) : List Bool :=
  ((List.range ws.tail.length).map fun i=>N.mk (ws.tail.length+3+i)).map fun v=>decide (v∈ls.map N.mk)

theorem bitsOp_val (ws ls : List ℕ) : bitsOp.val (ws.map N.mk,ls.map N.mk)=flags ws ls := by
  change (((List.range (ws.map N.mk).tail.length).map fun i=>candLabel.val ((ws.map N.mk).tail.length,i)).map
    fun v=>memN.val (v,ls.map N.mk))=_
  have e : (ws.map N.mk).tail.length=ws.tail.length := by cases ws <;> simp
  rw [e]
  simp only [memN_val]
  rfl

theorem getD_bits : ∀ (bs : List Bool) (i : ℕ),
    (PackedAdd.value bs).bits.getD i false=bs.getD i false
  | [],i => by simp [PackedAdd.value]
  | b::bs,i => by
    have ih:=getD_bits bs
    change (Nat.bit b (PackedAdd.value bs)).bits.getD i false=_
    by_cases h : PackedAdd.value bs=0 → b=true
    · rw [Nat.bits_append_bit _ _ h]
      cases i with
      | zero => rfl
      | succ i => simpa using ih i
    · simp only [Classical.not_imp,Bool.not_eq_true] at h
      obtain ⟨h0,hb⟩:=h
      subst hb
      rw [h0]
      cases i with
      | zero => simp
      | succ i =>
        have e:=ih i
        rw [h0] at e
        simp only [List.getD_cons_succ]
        rw [←e]
        simp

theorem mask_getD (T : ℕ) (a ls : List ℕ) {i : ℕ} (hi : i<a.length) :
    (enc (maskOp.val ((T::a).map N.mk,ls.map N.mk))).getD i false=decide (a.length+3+i∈ls) := by
  change (PackedAdd.value (bitsOp.val ((T::a).map N.mk,ls.map N.mk))).bits.getD i false=_
  rw [getD_bits,bitsOp_val]
  simp only [flags,List.tail_cons]
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_map,List.getElem?_range hi]
  simp only [Option.map_some,Option.getD_some,decide_eq_decide]
  constructor
  · intro h
    obtain ⟨l,hl,e⟩:=List.mem_map.1 h
    rw [←N.mk.inj e];exact hl
  · intro h;exact List.mem_map.2 ⟨_,h,rfl⟩

def pairUp : Machine :=
  call (thenDo (side true) Numerals.machine) (thenDo (side false) Numerals.machine) join

def tell : Machine :=
  KeepLeft.machine (MapEnv.feed join (thenDo pairUp maskOp.tm))
    ClassicalSubsetSumVerifier.verifierCode.machine

theorem tell_val {w r : Word} {ws ls : List ℕ} (hw : Words.parse w=some ws)
    (hr : Words.parse r=some ls) :
    (execute tell w r).val=ClassicalSubsetSumVerifier.output w
      (enc (maskOp.val (ws.map N.mk,ls.map N.mk))) := by
  have rw' : (Words.read w).val=some ws := by rw [Words.read_value];exact hw
  have rr : (Words.read r).val=some ls := by rw [Words.read_value];exact hr
  rw [tell,pairUp,thenDo,KeepLeft.exact_result,MapEnv.feed_ok,join_ok,Compose.exact_result,
    invoke,Compose.exact_result,halves,ite_eq_left rfl,Compose.exact_result,
    halves,ite_eq_right (by decide),Parse.canonical rw',Parse.canonical rr,join_ok,
    show CompilePair.pairWord (enc (ws.map N.mk)) (enc (ls.map N.mk))=enc (ws.map N.mk,ls.map N.mk) from rfl,
    maskOp.run,ClassicalSubsetSumVerifier.execute_verifier]

theorem tell_any (w r : Word) : (execute tell w r).val=ClassicalSubsetSumVerifier.output w
    (execute (MapEnv.feed join (thenDo pairUp maskOp.tm)) w r).val := by
  rw [tell,KeepLeft.exact_result,ClassicalSubsetSumVerifier.execute_verifier]

theorem output_head (x r : Word) :
    (ClassicalSubsetSumVerifier.output x r).headD false=ClassicalSubsetSumVerifier.accepts x r := by
  unfold ClassicalSubsetSumVerifier.output
  cases ClassicalSubsetSumVerifier.accepts x r <;> rfl

theorem tell_sound {w r : Word} (h : (execute tell w r).val.headD false=true) :
    w∈ClassicalSubsetSum.SubsetSum := by
  rw [tell_any,output_head,ClassicalSubsetSumVerifier.accepts_iff] at h
  obtain ⟨T,as,e,pos,items,s⟩:=h
  refine (ClassicalSubsetSum.mem_iff w).2 ⟨T,as,e,⟨items,pos,?_⟩,
    ⟨_,(ClassicalSubsetSumArith.weight_filter as _).trans s⟩⟩
  rw [←s]
  exact ClassicalSubsetSumArith.maskSum_le as _

theorem maskSum_eq (T : ℕ) (a ls : List ℕ) :
    ClassicalSubsetSumArith.maskSum a (enc (maskOp.val ((T::a).map N.mk,ls.map N.mk)))=
      HullDecoding.weight (fun i : Fin a.length=>a[i]) (readCandidates a.length ls) := by
  rw [←ClassicalSubsetSumArith.weight_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,readCandidates,mask_getD T a ls i.isLt,
    decide_eq_true_eq]

theorem tell_checkWeight {w r : Word} {T : ℕ} {a ls : List ℕ} (hw : Words.parse w=some (T::a))
    (valid : (⟨a,T⟩ : ClassicalSubsetSum.Instance).Valid) (hr : Words.parse r=some ls) :
    (execute tell w r).val.headD false=
      HullLabelDecoder.checkWeight (fun i : Fin a.length=>a[i]) T (readCandidates a.length ls) := by
  rw [tell_val hw hr,output_head]
  apply Bool.eq_iff_iff.mpr
  rw [ClassicalSubsetSumVerifier.accepts_iff,HullLabelDecoder.checkWeight,decide_eq_true_eq,
    ←maskSum_eq T a ls]
  constructor
  · rintro ⟨T',a',e,-,-,s⟩
    obtain ⟨rfl,rfl⟩:=List.cons.inj (Option.some.inj (hw.symm.trans e))
    exact s
  · intro s
    exact ⟨T,a,hw,valid.2.1,valid.1,s⟩

end MostLikelyDelaunay.HullHardnessMachine
