-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.ClassicalSubsetSumArith

namespace MostLikelyDelaunay.ClassicalSubsetSumVerifier
open WordMachine StackTape Registers RegisterLink
open ClassesNative ClassicalSubsetSum ClassicalSubsetSumMachine
open ClassicalSubsetSumArith

def itemsOK (x r : Word) (v : ℕ) : Bool :=
  match Words.parse x with
  | some as => as.all (fun a=>decide (0<a)) && maskSum as r==v
  | none => false

def accepts (x r : Word) : Bool :=
  match Words.parse x with
  | some (T::as) => decide (0<T) && as.all (fun a=>decide (0<a)) && maskSum as r==T
  | _ => false

theorem sel_eq (r : Word) : (top r).getD false=r.headD false := by cases r <;> rfl

theorem itemsOK_end (r acc : Word) : itemsOK [] r (value acc)=acc.all (fun b=>!b) := by
  have h : itemsOK [] r (value acc)=(0==value acc) := rfl
  rw [h]
  apply Bool.eq_iff_iff.mpr
  exact (beq_iff_eq.trans eq_comm).trans (value_eq_zero acc)

theorem itemsOK_item (ds rest r : Word) (v : ℕ) :
    itemsOK (enc ds ++ false::rest) r v=
      (decide (0<value ds) && decide ((if r.headD false then value ds else 0)≤v) &&
        itemsOK rest r.tail (v-(if r.headD false then value ds else 0))) := by
  unfold itemsOK
  rw [parse_enc]
  cases Words.parse rest with
  | none => simp
  | some as =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some,List.all_cons,maskSum,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨⟨h1,by omega⟩,h2,by omega⟩
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩;exact ⟨⟨h1,h3⟩,by omega⟩

theorem itemsOK_cut (ds tail r : Word) (v : ℕ) (ht : tail=[] ∨ tail=[true]) (hne : enc ds ++ tail≠[]) :
    itemsOK (enc ds ++ tail) r v=false := by
  unfold itemsOK
  rw [parse_cut ds tail ht hne]

theorem accepts_load (ds rest r : Word) :
    accepts (enc ds ++ false::rest) r=(decide (0<value ds) && itemsOK rest r (value ds)) := by
  unfold accepts itemsOK
  rw [parse_enc]
  cases Words.parse rest with
  | none => simp
  | some as => simp only [Option.map_some,Bool.and_assoc]

theorem accepts_cut (ds tail r : Word) (ht : tail=[] ∨ tail=[true]) : accepts (enc ds ++ tail) r=false := by
  by_cases e : enc ds ++ tail=[]
  · rw [e];rfl
  · unfold accepts
    rw [parse_cut ds tail ht e]

theorem accepts_iff (x r : Word) : accepts x r=true ↔ ∃ T as,Words.parse x=some (T::as) ∧
    0<T ∧ (∀ a∈as,0<a) ∧ maskSum as r=T := by
  unfold accepts
  cases Words.parse x with
  | none => simp
  | some vs =>
    cases vs with
    | nil => simp
    | cons T as =>
      show (decide (0<T) && as.all (fun a=>decide (0<a)) && maskSum as r==T)=true ↔ _
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨T,as,rfl,h1,h2,h3⟩
      · rintro ⟨T',as',e,h1,h2,h3⟩
        cases e
        exact ⟨⟨h1,h2⟩,h3⟩

theorem start_item' {x : Word} (hx : x≠[]) (r a t o : Word) :
    Steps code 1 (fr .start x r a t o) (fr (.sub0 ((top r).getD false) false false) x r.tail a t o) := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b x => exact start_item b x r a t o

theorem item_ok (sel : Bool) (ds rest r acc : Word) (pos : ds.any id=true)
    (hb : (subAll sel false acc ds).2=false) :
    Steps code (2*ds.length+1+((acc.drop ds.length).length+1)+((subAll sel false acc ds).1.length+1))
      (fr (.sub0 sel false false) (enc ds ++ false::rest) r acc [] [])
      (fr .start rest r (subAll sel false acc ds).1 [] []) := by
  have s1:=sub_ok sel ds false false acc rest r [] [] (by simpa using pos)
  have s2:=prop_ok (acc.drop ds.length) (subDigits sel false acc ds).2 rest r
    ((subDigits sel false acc ds).1.reverseAux []) [] hb
  have s3:=rev_ok ((propBits (subDigits sel false acc ds).2 (acc.drop ds.length)).1.reverseAux
    ((subDigits sel false acc ds).1.reverseAux [])) rest r [] []
  refine retime (append _ s1 (append _ s2 s3)) ?_ ?_
  · simp only [subAll_length,List.reverseAux_eq,List.length_append,List.length_reverse,List.length_nil,
      sub_length,prop_length]
    omega
  · simp only [subAll,List.reverseAux_eq,List.reverse_append,List.reverse_reverse,List.append_nil]

theorem item_under (sel : Bool) (ds rest r acc : Word) (pos : ds.any id=true)
    (hb : (subAll sel false acc ds).2=true) :
    Halts (fr (.sub0 sel false false) (enc ds ++ false::rest) r acc [] []) []
      (2*ds.length+1+(acc.drop ds.length).length) :=
  Halts.after (sub_ok sel ds false false acc rest r [] [] (by simpa using pos))
    (prop_under (acc.drop ds.length) (subDigits sel false acc ds).2 rest r _ [] hb)

theorem items_end (W : ℕ) (r acc : Word) (ha : acc.length≤W) :
    Halts (fr .start [] r acc [] []) (bif itemsOK [] r (value acc) then [true] else [])
      (([] : Word).length*(2*W+5)+W+2) := by
  rw [itemsOK_end]
  exact ((zero_run acc [] r [] []).after (start_end r acc [] [])).mono
    (by simp only [List.length_nil,Nat.zero_mul,Nat.zero_add];omega)

private theorem budget {d R a m W : ℕ} (ha : a≤W) (hm : m≤W) :
    1+(2*d+1+(a+1)+(m+1)+(R*(2*W+5)+W+2))≤(2*d+1+R)*(2*W+5)+W+2 := by
  nlinarith [Nat.zero_le (d*W)]

theorem items_run (W : ℕ) : ∀ (n : ℕ) (x r acc : Word),x.length≤n → x.length≤W → acc.length≤W →
    Halts (fr .start x r acc [] []) (bif itemsOK x r (value acc) then [true] else [])
      (x.length*(2*W+5)+W+2) := by
  intro n
  induction n with
  | zero =>
    intro x r acc hn _ ha
    obtain rfl : x=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact items_end W r acc ha
  | succ n ih =>
    intro x r acc hn hx ha
    rcases numeral_cases x with ⟨ds,rest,rfl⟩|⟨ds,tail,ht,rfl⟩
    · have lx : (enc ds ++ false::rest).length=2*ds.length+1+rest.length := by
        simp only [List.length_append,enc_length,List.length_cons];omega
      have s0 : Steps code 1 (fr .start (enc ds ++ false::rest) r acc [] [])
          (fr (.sub0 (r.headD false) false false) (enc ds ++ false::rest) r.tail acc [] []) := by
        rw [←sel_eq];exact start_item' (by simp) r acc [] []
      by_cases pos : ds.any id=true
      · cases hb : (subAll (r.headD false) false acc ds).2 with
        | false =>
          obtain ⟨le,val⟩:=subAll_ok hb
          have hd : (acc.drop ds.length).length≤W := by rw [List.length_drop];omega
          have hm : (subAll (r.headD false) false acc ds).1.length≤W := by
            rw [subAll_length,List.length_drop];omega
          have I:=ih rest r.tail _ (by omega) (by omega) hm
          have out : itemsOK (enc ds ++ false::rest) r (value acc)=
              itemsOK rest r.tail (value (subAll (r.headD false) false acc ds).1) := by
            rw [itemsOK_item,val,decide_eq_true ((value_pos ds).2 pos),decide_eq_true le]
            rfl
          rw [out]
          refine ((I.after (item_ok _ ds rest r.tail acc pos hb)).after s0).mono ?_
          have:=budget (d:=ds.length) (R:=rest.length) hd hm
          rw [lx];omega
        | true =>
          have lt:=subAll_under hb
          have out : itemsOK (enc ds ++ false::rest) r (value acc)=false := by
            rw [itemsOK_item,decide_eq_false (Nat.not_le.mpr lt)];simp
          rw [out]
          have hd : (acc.drop ds.length).length≤W := by rw [List.length_drop];omega
          refine ((item_under _ ds rest r.tail acc pos hb).after s0).mono ?_
          have k:=Nat.le_mul_of_pos_right (2*ds.length+1+rest.length) (show 0<2*W+5 by omega)
          rw [lx];omega
      · have Z:=sub_zero (r.headD false) ds false false acc rest r.tail [] [] (by simpa using pos)
        have out : itemsOK (enc ds ++ false::rest) r (value acc)=false := by
          have : ¬0<value ds := fun h=>pos ((value_pos ds).1 h)
          rw [itemsOK_item,decide_eq_false this];rfl
        rw [out]
        refine (Z.after s0).mono ?_
        have k:=Nat.le_mul_of_pos_right (2*ds.length+1+rest.length) (show 0<2*W+5 by omega)
        rw [lx];omega
    · by_cases e : enc ds ++ tail=[]
      · rw [e];exact items_end W r acc ha
      · have s0:=start_item' e r acc [] []
        have Z:=sub_cut ((top r).getD false) ds false false acc tail r.tail [] [] ht
        rw [itemsOK_cut ds tail r _ ht e]
        have lx : (enc ds ++ tail).length=2*ds.length+tail.length := by
          simp only [List.length_append,enc_length]
        have pos : 0<(enc ds ++ tail).length := List.length_pos_of_ne_nil e
        refine (Z.after s0).mono ?_
        have k:=Nat.le_mul_of_pos_right (2*ds.length+tail.length) (show 0<2*W+5 by omega)
        rw [lx] at pos ⊢;omega

private theorem run_budget {d R : ℕ} :
    2*d+1+(d+1+(R*(2*(2*d+1+R)+5)+(2*d+1+R)+2))≤(2*d+1+R+2)*(2*(2*d+1+R)+6) := by
  nlinarith [Nat.zero_le (d*R),Nat.zero_le (d*d),Nat.zero_le (R*R)]

theorem run_ok (x r : Word) :
    Halts (fr (.load0 false) x r [] [] []) (bif accepts x r then [true] else [])
      ((x.length+2)*(2*x.length+6)) := by
  rcases numeral_cases x with ⟨ds,rest,rfl⟩|⟨ds,tail,ht,rfl⟩
  · have lx : (enc ds ++ false::rest).length=2*ds.length+1+rest.length := by
      simp only [List.length_append,enc_length,List.length_cons];omega
    rw [accepts_load]
    by_cases pos : ds.any id=true
    · have s1:=load_ok ds false rest r [] [] [] (by simpa using pos)
      have s2:=rev_ok (ds.reverseAux []) rest r [] []
      simp only [List.reverseAux_eq,List.reverse_reverse,List.append_nil,List.length_reverse] at s2 s1
      have I:=items_run (enc ds ++ false::rest).length rest.length rest r ds le_rfl (by omega) (by omega)
      rw [decide_eq_true ((value_pos ds).2 pos),Bool.true_and]
      refine ((I.after s2).after s1).mono ?_
      simp only [lx]
      linarith [run_budget (d:=ds.length) (R:=rest.length)]
    · have Z:=load_zero ds false rest r [] [] [] (by simpa using pos)
      rw [decide_eq_false (fun h=>pos ((value_pos ds).1 h)),Bool.false_and]
      refine Z.mono ?_
      have k:=Nat.le_mul_of_pos_right (2*ds.length+1+rest.length+2)
        (show 0<2*(2*ds.length+1+rest.length)+6 by omega)
      rw [lx];omega
  · rw [accepts_cut ds tail r ht]
    refine (load_cut ds false tail r [] [] [] ht).mono ?_
    have k:=Nat.le_mul_of_pos_right (2*ds.length+tail.length+2)
      (show 0<2*(2*ds.length+tail.length)+6 by omega)
    simp only [List.length_append,enc_length];omega

def runP : FaceCost.P := .times (.plus .var (.k 2)) (.plus (.times (.k 2) .var) (.k 6))

def output (x r : Word) : Word := bif accepts x r then [true] else []

def verifierCode : WordKernel.WordCode := ⟨Driver.machine (k:=2) code runP,.var⟩

theorem first_eq (x r : Word) : Driver.first 25 2 x r=fr (.load0 false) x r [] [] [] := by
  show (⟨0,Fin.cons x (Fin.cons r fun _=>[]),[]⟩ : Frame 25 4)=⟨st (.load0 false),![x,r,[],[]],[]⟩
  congr 1
  funext j;fin_cases j <;> rfl

theorem execute_verifier (x r : Word) : (execute verifierCode.machine x r).val=output x r := by
  refine Driver.execute_program (k:=2) code runP output (fun x r=>?_) x r
  obtain ⟨n,z,hn,path,stop,out⟩:=run_ok x r
  refine ⟨n,z,hn.trans ?_,by rw [first_eq];exact path,stop,?_⟩
  · change _≤(x.length+r.length+2)*(2*(x.length+r.length)+6)
    exact Nat.mul_le_mul (by omega) (by omega)
  · rw [out];unfold output;cases accepts x r <;> rfl

theorem kernel_accept (i : WordKernel.WordCode) (x : Word) (t : Fin (i.clock.atN x.length)→Bool) :
    (WordKernel.wordKernel i).accept x t=(execute i.machine x (List.ofFn t)).val.headD false :=
  rfl

theorem accept_eq (x : Word) (t : Fin x.length→Bool) :
    (WordKernel.wordKernel verifierCode).accept x t=accepts x (List.ofFn t) := by
  refine (kernel_accept verifierCode x t).trans ?_
  rw [execute_verifier]
  show (bif accepts x (List.ofFn t) then [true] else []).headD false=accepts x (List.ofFn t)
  cases accepts x (List.ofFn t) <;> rfl

theorem certificate (x : Word) :
    x∈SubsetSum ↔ ∃ t : Fin x.length→Bool,accepts x (List.ofFn t)=true := by
  rw [mem_iff]
  constructor
  · rintro ⟨T,as,e,v,S,hS⟩
    have len:=parse_length x _ e
    simp only [List.length_cons] at len
    let t : Fin x.length→Bool := fun j=>
      if h : j.val<as.length then decide ((⟨j.val,h⟩ : Fin as.length)∈S) else false
    have hS' : S=Finset.univ.filter fun i : Fin as.length=>(List.ofFn t).getD i false=true := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [getD_lt (by simp only [List.length_ofFn];omega),List.getElem_ofFn]
      simp [t,i.isLt]
    refine ⟨t,(accepts_iff x _).2 ⟨T,as,e,v.2.1,v.1,?_⟩⟩
    rw [←weight_filter,←hS']
    exact hS
  · rintro ⟨t,h⟩
    obtain ⟨T,as,e,hT,hpos,hsum⟩:=(accepts_iff x _).1 h
    refine ⟨T,as,e,⟨hpos,hT,hsum ▸ maskSum_le as _⟩,
      Finset.univ.filter fun i=>(List.ofFn t).getD i false=true,?_⟩
    rw [weight_filter];exact hsum

theorem mem_nativeNP : SubsetSum∈NativeNP := by
  refine ⟨verifierCode,fun x=>?_⟩
  rw [certificate]
  exact exists_congr fun t=>by rw [accept_eq]

def NativeComplete (L : Classes.Language) : Prop :=
  L∈NativeNP ∧ ∀ L'∈NativeNP,∃ f : Machine,∀ x,x∈L' ↔ ((WordKernel.wordMap f).run x).val∈L

theorem complete_iff_hard : NativeComplete SubsetSum ↔ SubsetSumHard :=
  ⟨fun h=>h.2,fun h=>⟨mem_nativeNP,h⟩⟩

end MostLikelyDelaunay.ClassicalSubsetSumVerifier
