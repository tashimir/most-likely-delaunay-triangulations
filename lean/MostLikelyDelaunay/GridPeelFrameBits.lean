-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelCandidateBits
import MostLikelyDelaunay.GridPeelSearchCost

namespace MostLikelyDelaunay.GridPeelListBits
open BitArithmeticWords GridContourPeeling

def candidates (s : Frame ℕ) (ns : List ℕ) : Meter (Option (List ℕ)) :=
  let p:=checkOne s ns ns
  match p.val with
  | some mid => ⟨some mid,p.cost+1⟩
  | none =>
    let q:=checkOne s ns ns.reverse
    ⟨q.val,p.cost+q.cost+(ns.map (fun x => x+2)).sum+3⟩

theorem candidates_spec (s : Frame ℕ) (ns : List ℕ) (h n : ℕ) (fn : Fits h ns)
    (fs : Fits h s.outline) (ln : ns.length≤n) (ls : s.outline.length≤n) :
    (candidates s ns).val=candidate s ns ∧ (candidates s ns).cost≤3*score h n := by
  have fr : Fits h ns.reverse := fun x hx => fn x (List.mem_reverse.mp hx)
  obtain ⟨eq,tc⟩ := check_spec s ns ns h n fn fn fs ln ln ls
  obtain ⟨er,rc⟩ := check_spec s ns ns.reverse h n fn fr fs ln (by simpa using ln) ls
  have cp := copy_bound h ns fn
  have mono := Nat.mul_le_mul_right (h+2) ln
  change _=[ns,ns.reverse].findSome? (one s ns) ∧ _
  cases first : one s ns ns with
  | none =>
    simp only [candidates,eq,first,List.findSome?_cons,List.findSome?_nil,er]
    constructor
    · cases one s ns ns.reverse <;> rfl
    · dsimp [score] at *; nlinarith [Nat.zero_le (n*n*h),Nat.zero_le (n*h),Nat.zero_le (n*n)]
  | some x =>
    simp only [candidates,eq,first,List.findSome?_cons]
    exact ⟨trivial,by dsimp [score] at *; nlinarith [Nat.zero_le (n*n*h)]⟩

def keepActive (active : List ℕ) : List ℕ→Meter (List ℕ)
  | [] => ⟨[],1⟩
  | x::xs =>
    let m:=contains x active
    let t:=keepActive active xs
    ⟨if m.val then x::t.val else t.val,m.cost+t.cost+x+3⟩

theorem keep_spec (active xs : List ℕ) (h n : ℕ) (fa : Fits h active) (fx : Fits h xs)
    (la : active.length≤n) :
    (keepActive active xs).val=xs.filter (fun x => decide (x∈active)) ∧
    (keepActive active xs).cost≤xs.length*(n*(5*h+6)+h+4)+1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [keepActive]⟩
  | cons x xs ih =>
    obtain ⟨eq,tc⟩:=contains_spec h x active (fx x List.mem_cons_self) fa
    obtain ⟨rest,cost⟩:=ih (fun y hy => fx y (.tail _ hy))
    have hx := fx x List.mem_cons_self
    have mono:=Nat.mul_le_mul_right (5*h+6) la
    constructor
    · simp only [keepActive,eq,rest,List.filter_cons]
    · dsimp only [keepActive,List.length_cons]
      nlinarith

def find {α β : Type} (f : α→Meter (Option β)) : List α→Meter (Option β)
  | [] => ⟨none,1⟩
  | x::xs =>
    let a:=f x
    match a.val with
    | some r => ⟨some r,a.cost+1⟩
    | none => let r:=find f xs; ⟨r.val,a.cost+r.cost+1⟩

theorem find_spec {α β : Type} (f : α→Meter (Option β)) (xs : List α) (C : ℕ)
    (bound : ∀ x∈xs,(f x).cost≤C) :
    (find f xs).val=xs.findSome? (fun x => (f x).val) ∧ (find f xs).cost≤xs.length*(C+1)+1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [find]⟩
  | cons x xs ih =>
    have one:=bound x List.mem_cons_self
    obtain ⟨eq,tail⟩:=ih (fun y hy => bound y (.tail _ hy))
    cases r : (f x).val <;> simp [find,r,eq] <;> nlinarith

end MostLikelyDelaunay.GridPeelListBits
