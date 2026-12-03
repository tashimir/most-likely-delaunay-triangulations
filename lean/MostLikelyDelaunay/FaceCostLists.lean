-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.FaceCost.Code

variable {α β γ : Type} [Width α] [Width β] [Width γ]

theorem appendWidth (xs ys : List α) : width (xs++ys)+1 = width xs+width ys := by
  induction xs with
  | nil => change width ys + 1 = 1+width ys; omega
  | cons a xs ih =>
    change width a+1+width (xs++ys)+1 = width a+1+width xs+width ys; omega

def appendC : Code (List α × List α) (List α) :=
  ⟨fun x => x.1++x.2,width,.times (.k 2) .var,fun ⟨l,r⟩ => by
    have := appendWidth l r
    change width (l++r)+(width l+width r+1) ≤ 2*(width l+width r+1); omega⟩

def singletonC (x : Code α β) : Code α (List β) := compose
  (⟨fun a : β => [a],fun _ => 1,.plus .var (.k 3),fun a => by
    change width a+1+1+1 ≤ width a+3; omega⟩ : Code β (List β)) x

def cartC : Code (List α × List β) (List (α × β)) where
  val x := x.1.flatMap (fun a => x.2.map (fun b => (a,b)))
  cost x := (x.1.length+1)*(x.2.length+1)*(width x+1)
  cap := let s := P.plus .var (.k 1); .plus (.times (.k 2) (.times (.times s s) s)) (.k 1)
  valid := by
    rintro ⟨xs,ys⟩
    let N := width xs+width ys+1
    have lx : xs.length+1≤N+1 := by have := length_le_width xs; dsimp [N]; omega
    have ly : ys.length+1≤N+1 := by have := length_le_width ys; dsimp [N]; omega
    have count : (xs.flatMap (fun a => ys.map (fun b => (a,b)))).length = xs.length*ys.length := by
      simp [List.length_flatMap]
    have elems : ∀ z ∈ xs.flatMap (fun a => ys.map (fun b => (a,b))), width z ≤ N := by
      intro z hz
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact Nat.add_le_add_right (Nat.add_le_add (width_le_of_mem ha) (width_le_of_mem hb)) 1
    have sz := listWidth_bound _ N elems
    rw [count] at sz
    have lc := Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul lx ly)
    have lo := Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul (show xs.length ≤ N+1 by omega)
      (show ys.length ≤ N+1 by omega))
    change width (xs.flatMap (fun a => ys.map (fun b => (a,b)))) + (xs.length+1)*(ys.length+1)*(N+1) ≤ 2*((N+1)*(N+1)*(N+1))+1
    omega

def findTagged : Code (List (Bool × α)) (Option α) where
  val xs := (xs.find? Prod.fst).map Prod.snd
  cost xs := width xs + xs.length + 1
  cap := .plus (.times (.k 3) .var) (.k 3)
  valid xs := by
    have len := length_le_width xs
    cases f : xs.find? Prod.fst with
    | none => change 1+(width xs+xs.length+1) ≤ 3*width xs+3; omega
    | some y =>
      have h := width_le_of_mem (List.mem_of_find?_eq_some f)
      change width y.1+width y.2+1 ≤ width xs at h
      change width y.2+1+(width xs+xs.length+1) ≤ 3*width xs+3
      omega

def findWith (xs : Code α (List β)) (test : Code (α × β) Bool) : Code α (Option β) :=
  compose findTagged (mapWith xs (pair test sndC))

omit [Width β] in
theorem tagged_find (xs : List β) (f : β → Bool) :
    ((xs.map (fun b => (f b,b))).find? Prod.fst).map Prod.snd = xs.find? f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    cases h : f a <;> first | exact ih | rfl

theorem findWith_val (xs : Code α (List β)) (test : Code (α × β) Bool) (x : α) :
    (findWith xs test).val x = (xs.val x).find? (fun b => test.val (x,b)) := tagged_find ..

def allC : Code (List Bool) Bool :=
  ⟨fun bs => bs.all id,fun bs => bs.length+1,.plus .var (.k 2),fun bs => by
    have := length_le_width bs; change 1+(bs.length+1) ≤ width bs+2; omega⟩

def optionC (o : Code α (Option β)) (noneCase : Code α γ) (someCase : Code (α × β) γ) :
    Code α γ where
  val x := match o.val x with | none => noneCase.val x | some a => someCase.val (x,a)
  cost x := o.cost x + (match o.val x with | none => noneCase.cost x | some a => someCase.cost (x,a)) + 1
  cap := .plus (.plus (.plus o.cap noneCase.cap) (.comp someCase.cap (.plus (.plus .var o.cap) (.k 1)))) (.k 1)
  valid x := by
    have ho := o.valid x
    change _ ≤ o.cap.atN _+noneCase.cap.atN _+someCase.cap.atN (width x+o.cap.atN _+1)+1
    cases hz : o.val x with
    | none => dsimp only; have := noneCase.valid x; omega
    | some a =>
      rw [hz] at ho; change width a+1+o.cost x ≤ _ at ho
      have w : width (x,a) ≤ width x+o.cap.atN (width x)+1 := by
        change width x+width a+1 ≤ _; omega
      have := (someCase.valid (x,a)).trans (someCase.cap.monotone w)
      dsimp only; omega

end MostLikelyDelaunay.FaceCost.Code
