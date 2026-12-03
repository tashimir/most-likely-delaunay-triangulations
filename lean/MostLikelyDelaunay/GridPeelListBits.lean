-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridForestBits

namespace MostLikelyDelaunay.GridPeelListBits
open BitArithmeticWords

def Fits (h : ℕ) (xs : List ℕ) := ∀ x∈xs,x≤h

def equal (u v : ℕ) : Meter Bool :=
  let r := GridForestBits.compare (List.replicate u true) (List.replicate v true)
  ⟨r.val,r.cost+u+v+2⟩

theorem equal_spec (u v : ℕ) : (equal u v).val=decide (u=v) ∧ (equal u v).cost≤4*u+v+5 := by
  have ⟨ok,bound⟩ := GridForestBits.compare_correct (List.replicate u true) (List.replicate v true)
  have iff : List.replicate u true=List.replicate v true ↔ u=v :=
    ⟨fun e => by simpa using congrArg List.length e,fun e => e ▸ rfl⟩
  simp only [List.length_replicate] at bound
  exact ⟨by simp only [equal,ok,iff],by dsimp only [equal]; omega⟩

def contains (u : ℕ) : List ℕ→Meter Bool
  | [] => ⟨false,1⟩
  | x::xs =>
    let test := equal u x
    if test.val then ⟨true,test.cost+1⟩ else
      let r := contains u xs; ⟨r.val,test.cost+r.cost+1⟩

theorem contains_spec (h u : ℕ) (xs : List ℕ) (hu : u≤h) (fit : Fits h xs) :
    (contains u xs).val=decide (u∈xs) ∧ (contains u xs).cost≤xs.length*(5*h+6)+1 := by
  induction xs with
  | nil => simp [contains]
  | cons x xs ih =>
    have ⟨eq,tc⟩ := equal_spec u x
    have hx := fit x List.mem_cons_self
    have ⟨same,bound⟩ := ih (fun w hw => fit w (.tail _ hw))
    have budget : (equal u x).cost+1≤5*h+6 := by omega
    by_cases hit : u=x
    · have test : (equal u x).val=true := by rw [eq]; exact decide_eq_true hit
      rw [contains,ite_eq_left test]
      exact ⟨(decide_eq_true (List.mem_cons.mpr (.inl hit))).symm,by simp only [List.length_cons]; nlinarith⟩
    · have test : (equal u x).val=false := by rw [eq]; exact decide_eq_false hit
      simp [contains,test,hit,same]
      nlinarith

def all (f : ℕ→Meter Bool) : List ℕ→Meter Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let a:=f x
    if a.val then let r:=all f xs; ⟨r.val,a.cost+r.cost+1⟩ else ⟨false,a.cost+1⟩

theorem all_spec (f : ℕ→Meter Bool) (xs : List ℕ) (C : ℕ) (bounded : ∀ x∈xs,(f x).cost≤C) :
    (all f xs).val=xs.all (fun x => (f x).val) ∧ (all f xs).cost≤xs.length*(C+1)+1 := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    have base := bounded x List.mem_cons_self
    obtain ⟨ok,tail⟩ := ih (fun w hw => bounded w (.tail _ hw))
    cases e : (f x).val <;> simp [all,e,ok] <;> nlinarith

def unique : List ℕ→Meter Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let p:=contains x xs
    if p.val then ⟨false,p.cost+1⟩ else let r:=unique xs; ⟨r.val,p.cost+r.cost+1⟩

theorem unique_spec (xs : List ℕ) (h : ℕ) (fit : Fits h xs) :
    (unique xs).val=decide xs.Nodup ∧ (unique xs).cost≤(xs.length+1)^2*(5*h+8) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    have sub : Fits h xs := fun w hw => fit w (.tail _ hw)
    obtain ⟨hit,time⟩ := contains_spec h x xs (fit x List.mem_cons_self) sub
    obtain ⟨tail,prev⟩ := ih sub
    by_cases found : x∈xs
    · have test : (contains x xs).val=true := by rw [hit]; exact decide_eq_true found
      simp [unique,test,found]
      nlinarith [Nat.zero_le (xs.length^2*h)]
    · have test : (contains x xs).val=false := by rw [hit]; exact decide_eq_false found
      simp [unique,test,found,tail]
      nlinarith

end MostLikelyDelaunay.GridPeelListBits
