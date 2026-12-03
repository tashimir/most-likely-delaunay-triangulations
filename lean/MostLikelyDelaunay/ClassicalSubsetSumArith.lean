-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.ClassicalSubsetSum
import MostLikelyDelaunay.ClassicalSubsetSumMachine

namespace MostLikelyDelaunay.ClassicalSubsetSumArith
open WordMachine StackTape ClassicalSubsetSum ClassicalSubsetSumMachine

def value : Word → ℕ
  | [] => 0
  | b::w => 2*value w+b.toNat

theorem value_lt (w : Word) : value w<2^w.length := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    have := Bool.toNat_le b
    simp only [value,List.length_cons,pow_succ]
    omega

theorem value_tail (acc : Word) : value acc=2*value acc.tail+((top acc).getD false).toNat := by
  cases acc <;> rfl

theorem value_eq_zero (w : Word) : value w=0 ↔ w.all (fun b=>!b)=true := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    cases b with
    | false =>
      have e : (false::w).all (fun b=>!b)=w.all (fun b=>!b) := rfl
      rw [e,←ih]
      change 2*value w+0=0 ↔ value w=0
      constructor <;> intro h <;> omega
    | true =>
      have e : (true::w).all (fun b=>!b)=false := rfl
      rw [e]
      change 2*value w+1=0 ↔ false=true
      simp

theorem value_pos (w : Word) : 0<value w ↔ w.any id=true := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    cases b with
    | false =>
      have e : (false::w).any id=w.any id := rfl
      rw [e,←ih]
      change 0<2*value w+0 ↔ 0<value w
      constructor <;> intro h <;> omega
    | true =>
      have e : (true::w).any id=true := rfl
      rw [e]
      change 0<2*value w+1 ↔ true=true
      simp

theorem bit_value (d : Bool) (w : Word) : Nat.bit d (value w)=value (d::w) := by
  rw [Nat.bit_val];rfl

theorem enc_length (ds : Word) : (enc ds).length=2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (true::d::enc ds).length=_
    simp only [List.length_cons,ih];ring

theorem parse_enc (ds rest : Word) :
    Words.parse (enc ds ++ false::rest)=(Words.parse rest).map (value ds::·) := by
  induction ds with
  | nil =>
    change Words.parse (false::rest)=_
    rw [Words.parse];rfl
  | cons d ds ih =>
    change Words.parse (true::d::(enc ds ++ false::rest))=_
    rw [Words.parse,ih]
    cases Words.parse rest with
    | none => rfl
    | some vs =>
      change some (Nat.bit d (value ds)::vs)=_
      rw [bit_value];rfl

theorem parse_cut (ds tail : Word) (ht : tail=[] ∨ tail=[true]) (hne : enc ds ++ tail≠[]) :
    Words.parse (enc ds ++ tail)=none := by
  induction ds with
  | nil =>
    rcases ht with rfl|rfl
    · exact absurd rfl hne
    · rfl
  | cons d ds ih =>
    change Words.parse (true::d::(enc ds ++ tail))=none
    rw [Words.parse]
    by_cases e : enc ds ++ tail=[]
    · rw [e,Words.parse];rfl
    · rw [ih e];rfl

theorem numeral_cases (x : Word) :
    (∃ ds rest,x=enc ds ++ false::rest) ∨ ∃ ds tail,(tail=[] ∨ tail=[true]) ∧ x=enc ds ++ tail := by
  induction x using Words.parse.induct with
  | case1 => exact .inr ⟨[],[],.inl rfl,rfl⟩
  | case2 xs _ => exact .inl ⟨[],xs,rfl⟩
  | case3 => exact .inr ⟨[],[true],.inr rfl,rfl⟩
  | case4 b xs ih =>
    rcases ih with ⟨ds,rest,rfl⟩|⟨ds,tail,ht,rfl⟩
    · exact .inl ⟨b::ds,rest,rfl⟩
    · exact .inr ⟨b::ds,tail,ht,rfl⟩

theorem parse_length (x : Word) : ∀ vs,Words.parse x=some vs → vs.length≤x.length := by
  induction x using Words.parse.induct with
  | case1 =>
    intro vs h
    rw [Words.parse] at h
    cases h;exact le_rfl
  | case2 xs ih =>
    intro vs h
    rw [Words.parse] at h
    cases e:Words.parse xs with
    | none => rw [e] at h;cases h
    | some ws =>
      rw [e] at h;cases h
      have := ih ws e
      simp only [List.length_cons];omega
  | case3 =>
    intro vs h
    rw [Words.parse] at h
    cases h
  | case4 b xs ih =>
    intro vs h
    rw [Words.parse] at h
    cases e:Words.parse xs with
    | none => rw [e] at h;cases h
    | some ws =>
      cases ws with
      | nil => rw [e] at h;cases h
      | cons n ws =>
        rw [e] at h
        change some (Nat.bit b n::ws)=some vs at h
        cases h
        have := ih _ e
        simp only [List.length_cons] at this ⊢;omega

def subAll (sel β : Bool) (acc ds : Word) : Word × Bool :=
  ((subDigits sel β acc ds).1++(propBits (subDigits sel β acc ds).2 (acc.drop ds.length)).1,
    (propBits (subDigits sel β acc ds).2 (acc.drop ds.length)).2)

theorem prop_length (β : Bool) (acc : Word) : (propBits β acc).1.length=acc.length := by
  induction acc generalizing β with
  | nil => rfl
  | cons c cs ih => simp only [propBits,List.length_cons,ih]

theorem sub_length (sel β : Bool) (acc ds : Word) : (subDigits sel β acc ds).1.length=ds.length := by
  induction ds generalizing β acc with
  | nil => rfl
  | cons d ds ih => simp only [subDigits,List.length_cons,ih]

theorem subAll_length (sel β : Bool) (acc ds : Word) :
    (subAll sel β acc ds).1.length=ds.length+(acc.drop ds.length).length := by
  simp only [subAll,List.length_append,sub_length,prop_length]

theorem borrow_bit (c e β : Bool) :
    c.toNat+2*(borrow c e β).toNat=(c ^^ e ^^ β).toNat+e.toNat+β.toNat := by
  cases c <;> cases e <;> cases β <;> rfl

theorem prop_bit (c β : Bool) : c.toNat+2*(!c&&β).toNat=(c ^^ β).toNat+β.toNat := by
  cases c <;> cases β <;> rfl

theorem prop_value (β : Bool) (acc : Word) :
    value acc+2^acc.length*(propBits β acc).2.toNat=value (propBits β acc).1+β.toNat := by
  induction acc generalizing β with
  | nil => simp [propBits,value]
  | cons c cs ih =>
    have h:=ih (!c&&β)
    have b:=prop_bit c β
    simp only [propBits,value,List.length_cons,pow_succ]
    linarith

theorem subAll_nil (sel β : Bool) (acc : Word) : subAll sel β acc []=propBits β acc := by
  simp [subAll,subDigits]

theorem subAll_cons (sel β d : Bool) (acc ds : Word) :
    subAll sel β acc (d::ds)=
      (((top acc).getD false ^^ (d&&sel) ^^ β)::
          (subAll sel (borrow ((top acc).getD false) (d&&sel) β) acc.tail ds).1,
        (subAll sel (borrow ((top acc).getD false) (d&&sel) β) acc.tail ds).2) := by
  simp only [subAll,subDigits,List.length_cons,←List.drop_tail,List.cons_append]

theorem subAll_value (sel : Bool) (ds : Word) : ∀ (β : Bool) (acc : Word),
    value acc+2^(subAll sel β acc ds).1.length*(subAll sel β acc ds).2.toNat=
      value (subAll sel β acc ds).1+(if sel then value ds else 0)+β.toNat := by
  induction ds with
  | nil =>
    intro β acc
    rw [subAll_nil,prop_length,prop_value]
    cases sel <;> simp [value]
  | cons d ds ih =>
    intro β acc
    have h:=ih (borrow ((top acc).getD false) (d&&sel) β) acc.tail
    have b:=borrow_bit ((top acc).getD false) (d&&sel) β
    have v:=value_tail acc
    rw [subAll_cons]
    simp only [List.length_cons,value,pow_succ]
    cases sel <;>
      simp only [Bool.and_false,Bool.and_true,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,
        Nat.add_zero] at h b ⊢ <;>
      linarith

theorem subAll_ok {sel : Bool} {acc ds : Word} (hb : (subAll sel false acc ds).2=false) :
    (if sel then value ds else 0)≤value acc ∧
      value (subAll sel false acc ds).1=value acc-(if sel then value ds else 0) := by
  have h:=subAll_value sel ds false acc
  rw [hb] at h
  simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
  omega

theorem subAll_under {sel : Bool} {acc ds : Word} (hb : (subAll sel false acc ds).2=true) :
    value acc<(if sel then value ds else 0) := by
  have h:=subAll_value sel ds false acc
  have l:=value_lt (subAll sel false acc ds).1
  rw [hb] at h
  simp only [Bool.toNat_true,Nat.mul_one,Bool.toNat_false,Nat.add_zero] at h
  omega

theorem getD_lt {α : Type} {l : List α} {i : ℕ} {d : α} (h : i<l.length) : l.getD i d=l[i] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h];rfl

def maskSum : List ℕ → Word → ℕ
  | [], _ => 0
  | a::as, r => (if r.headD false then a else 0)+maskSum as r.tail

theorem maskSum_le (as : List ℕ) (r : Word) : maskSum as r≤as.sum := by
  induction as generalizing r with
  | nil => exact le_rfl
  | cons a as ih =>
    have:=ih r.tail
    simp only [maskSum,List.sum_cons]
    split <;> omega

theorem maskSum_range (as : List ℕ) (r : Word) :
    maskSum as r=∑ i∈Finset.range as.length,if r.getD i false then as.getD i 0 else 0 := by
  induction as generalizing r with
  | nil => simp [maskSum]
  | cons a as ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    cases r with
    | nil => simp [maskSum,ih]
    | cons b r => simp [maskSum,ih,Nat.add_comm]

theorem weight_filter (as : List ℕ) (r : Word) :
    HullDecoding.weight (fun i : Fin as.length=>as[i])
      (Finset.univ.filter fun i=>r.getD i false=true)=maskSum as r := by
  rw [maskSum_range,HullDecoding.weight,Finset.sum_filter,
    ←Fin.sum_univ_eq_sum_range (fun i=>if r.getD i false then as.getD i 0 else 0) as.length]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [getD_lt i.isLt,Fin.getElem_fin]

end MostLikelyDelaunay.ClassicalSubsetSumArith
