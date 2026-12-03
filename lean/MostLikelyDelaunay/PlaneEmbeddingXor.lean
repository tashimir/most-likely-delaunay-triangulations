-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitArithmeticWords

namespace MostLikelyDelaunay.PlaneEmbeddingXor

open BitArithmeticWords

def Row : ℕ → Type
  | 0 => Bool
  | n+1 => Bool × Row n

def zero : (n : ℕ) → Row n
  | 0 => false
  | n+1 => (false,zero n)

def plus : (n : ℕ) → Row n → Row n → Row n
  | 0,a,b => xor a b
  | n+1,a,b => (xor a.1 b.1,plus n a.2 b.2)

def eval : (n : ℕ) → Row n → Row n → Bool
  | 0,a,_ => a
  | n+1,a,x => xor (a.1 && x.1) (eval n a.2 x.2)

theorem eval_plus (n : ℕ) (a b x : Row n) :
    eval n (plus n a b) x = xor (eval n a x) (eval n b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [plus,eval,ih]
    cases a.1 <;> cases b.1 <;> cases x.1 <;>
      cases eval n a.2 x.2 <;> cases eval n b.2 x.2 <;> decide

theorem eval_zero (n : ℕ) (x : Row n) : eval n (zero n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [eval,zero] using ih x.2

def satisfies (n : ℕ) (rs : List (Row n)) (x : Row n) : Prop :=
  ∀ r∈rs, eval n r x=false

def pivot (n : ℕ) : List (Row (n+1)) → Row n
  | [] => zero n
  | r::rs => if r.1 then r.2 else pivot n rs

theorem pivot_mem (n : ℕ) {rs : List (Row (n+1))} (existsLeading : ∃ r∈rs,r.1=true) :
    ∃ r∈rs,r.1=true ∧ pivot n rs=r.2 := by
  induction rs with
  | nil => simp at existsLeading
  | cons r rs ih =>
    by_cases h : r.1=true
    · exact ⟨r,List.mem_cons_self,h,by simp [pivot,h]⟩
    · obtain ⟨a,ha,lead⟩ := existsLeading
      have tail : a∈rs := (List.mem_cons.mp ha).resolve_left (fun eq => h (eq ▸ lead))
      obtain ⟨b,hb,lb,eq⟩ := ih ⟨a,tail,lead⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,lb,by simpa [pivot,h] using eq⟩

def clear (n : ℕ) (p : Row n) (r : Row (n+1)) : Row n :=
  if r.1 then plus n p r.2 else r.2

private theorem substituted (n : ℕ) (p : Row n) (r : Row (n+1)) (x : Row n) :
    eval n (clear n p r) x = eval (n+1) r (eval n p x,x) := by
  cases r with
  | mk head tail =>
    cases head <;> simp [clear,eval,eval_plus]

theorem extends_solution (n : ℕ) (p : Row n) (rs : List (Row (n+1))) (x : Row n)
    (sat : satisfies n (rs.map (clear n p)) x) :
    satisfies (n+1) rs (eval n p x,x) := by
  intro r hr
  rw [←substituted]
  exact sat _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem projects_solution (n : ℕ) (rs : List (Row (n+1))) (x : Row (n+1))
    (sat : satisfies (n+1) rs x) :
    satisfies n (rs.map (clear n (pivot n rs))) x.2 := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  by_cases lead : r.1=true
  · obtain ⟨q,hq,lq,eq⟩ := pivot_mem n ⟨r,hr,lead⟩
    have zeroq := sat q hq
    simp only [eval,lq,Bool.true_and] at zeroq
    have xeq : x.1=eval n (pivot n rs) x.2 := by
      rw [eq]
      revert zeroq
      cases x.1 <;> cases eval n q.2 x.2 <;> decide
    rw [substituted,←xeq]
    exact sat r hr
  · have h := sat r hr
    simpa [clear,eval,lead] using h

def solve : (n : ℕ) → List (Row n) → Meter (Row n)
  | 0, _ => ⟨false,1⟩
  | n+1,rs =>
    let p := pivot n rs
    let rest := solve n (rs.map (clear n p))
    ⟨(eval n p rest.val,rest.val),rest.cost+32*(n+2)*(rs.length+1)⟩

theorem solves (n : ℕ) (rs : List (Row n)) (possible : ∃ x, satisfies n rs x) :
    satisfies n rs (solve n rs).val := by
  induction n with
  | zero => obtain ⟨x,h⟩ := possible; exact h
  | succ n ih =>
    apply extends_solution
    obtain ⟨x,h⟩ := possible
    exact ih _ ⟨x.2,projects_solution n rs x h⟩

theorem polynomial (n : ℕ) (rs : List (Row n)) :
    (solve n rs).cost ≤ 32*(n+1)^2*(rs.length+1) := by
  induction n with
  | zero => simp [solve]; omega
  | succ n ih =>
    have le := ih (rs.map (clear n (pivot n rs)))
    simp only [List.length_map] at le
    simp only [solve]
    nlinarith [Nat.zero_le n,Nat.zero_le rs.length]

end MostLikelyDelaunay.PlaneEmbeddingXor
