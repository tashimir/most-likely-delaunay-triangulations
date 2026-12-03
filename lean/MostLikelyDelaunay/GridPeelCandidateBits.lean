-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelMiddleBits

namespace MostLikelyDelaunay.GridPeelListBits
open BitArithmeticWords GridContourPeeling

def checkOne (s : Frame ℕ) (ns order : List ℕ) : Meter (Option (List ℕ)) :=
  let p := interval s.left s.right order
  match p.val with
  | none => ⟨none,p.cost+1⟩
  | some mid =>
    let first:=contains s.left ns
    let last:=contains s.right ns
    let once:=unique mid
    let outside:=all (fun x => let c:=contains x s.outline; ⟨!c.val,c.cost+1⟩) mid
    let fan:=s.left::(mid++[s.right])
    let cover:=all (fun x => contains x fan) ns
    let copies:=(s.outline.map (fun i => i+2)).sum+(fan.map (fun i => i+2)).sum
    ⟨if first.val && last.val && once.val && outside.val && cover.val then some mid else none,
     p.cost+first.cost+last.cost+once.cost+outside.cost+cover.cost+copies+10⟩

theorem middle_subset (l r : ℕ) (xs : List ℕ) {mid : List ℕ} (valid : middle l r xs=some mid) :
    mid.length≤2*xs.length ∧ ∀ x∈mid,x∈xs := by
  let ys:=(xs++xs).dropWhile (fun v => v != l)
  have sub : ys <:+ xs++xs := List.dropWhile_suffix _
  cases eq : ys with
  | nil => change (if ys.isEmpty then _ else _)=_ at valid; simp [eq] at valid
  | cons a rest =>
    have form : (xs++xs).dropWhile (fun v => v != l)=a::rest := eq
    simp only [middle,form,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.drop_succ_cons,List.drop_zero] at valid
    split at valid
    next =>
      cases valid
      have pc : rest.takeWhile (fun v => v != r) <+: rest := List.takeWhile_prefix _
      rw [eq] at sub
      have size := sub.length_le
      simp only [List.length_cons,List.length_append] at size
      exact ⟨by have := pc.length_le; omega,fun x hx => by
        have el:=sub.subset (.tail a (pc.subset hx)); simpa using el⟩
    next => contradiction

def one (s : Frame ℕ) (ns order : List ℕ) : Option (List ℕ) := do
  let mid ← middle s.left s.right order
  if s.left∈ns ∧ s.right∈ns ∧ mid.Nodup ∧ (∀ x∈mid,x∉s.outline) ∧
      (∀ x∈ns,x∈s.left::(mid++[s.right])) then some mid else none

def score (h n : ℕ) := 500*(h+2)*(n+2)^2

theorem check_spec (s : Frame ℕ) (ns order : List ℕ) (h n : ℕ) (fn : Fits h ns) (fo : Fits h order)
    (fs : Fits h s.outline) (ln : ns.length≤n) (lo : order.length≤n) (ls : s.outline.length≤n) :
    (checkOne s ns order).val=one s ns order ∧ (checkOne s ns order).cost≤score h n := by
  have hl := fs s.left (by simp [Frame.outline])
  have hr := fs s.right (by simp [Frame.outline])
  obtain ⟨eq,time⟩:=interval_spec s.left s.right h order hl hr fo
  cases hm : middle s.left s.right order with
  | none =>
    simp [checkOne,one,eq,hm]
    have mono:=Nat.mul_le_mul_right (36*h+57) (Nat.succ_le_succ lo)
    dsimp [score]; nlinarith [Nat.zero_le (n^2*h)]
  | some mid =>
    obtain ⟨size,members⟩:=middle_subset _ _ _ hm
    have fm : Fits h mid := fun x hx => fo x (members x hx)
    let fan:=s.left::(mid++[s.right])
    have ff : Fits h fan := by
      intro x hx
      rcases List.mem_cons.mp hx with e|m
      · exact e ▸ hl
      · rcases List.mem_append.mp m with m|e
        · exact fm _ m
        · exact (List.mem_singleton.mp e) ▸ hr
    obtain ⟨a,ac⟩:=contains_spec h s.left ns hl fn
    obtain ⟨b,bc⟩:=contains_spec h s.right ns hr fn
    obtain ⟨c,cc⟩:=unique_spec mid h fm
    let away (x : ℕ) : Meter Bool := let v:=contains x s.outline; ⟨!v.val,v.cost+1⟩
    obtain ⟨d,dc⟩:=all_spec away mid (s.outline.length*(5*h+6)+2)
      (fun x hx => Nat.add_le_add_right (contains_spec h x s.outline (fm x hx) fs).2 1)
    obtain ⟨e,ec⟩:=all_spec (fun x => contains x fan) ns (fan.length*(5*h+6)+1)
      (fun x hx => (contains_spec h x fan (fn x hx) ff).2)
    have dv : (all away mid).val=true ↔ ∀ x∈mid,x∉s.outline := by
      rw [d,List.all_eq_true]; apply forall_congr'; intro x; apply forall_congr'; intro hx
      simp [away,(contains_spec h x s.outline (fm x hx) fs).1]
    have ev : (all (fun x => contains x fan) ns).val=true ↔ ∀ x∈ns,x∈fan := by
      rw [e,List.all_eq_true]; apply forall_congr'; intro x; apply forall_congr'; intro hx
      simp [(contains_spec h x fan (fn x hx) ff).1]
    have cost1:=copy_bound h s.outline fs
    have cost2:=copy_bound h fan ff
    constructor
    · dsimp only [checkOne,one]; rw [eq,hm]; dsimp only [Option.bind,Bind.bind]
      dsimp only [away] at dv
      dsimp only [fan] at ev
      simp only [a,b,c,Bool.and_eq_true,decide_eq_true_eq,dv,ev]
      congr 1
      simp only [and_assoc]
    · dsimp only [checkOne]; rw [eq,hm]; dsimp only
      change _ + (all away mid).cost + _ + _ + 10≤score h n
      have size1 : mid.length≤2*n := le_trans size (Nat.mul_le_mul_left _ lo)
      have size2 : fan.length≤2*n+2 := by simp [fan]; omega
      have v1 := Nat.mul_le_mul_right (36*h+57) (Nat.succ_le_succ lo)
      have v2 := Nat.mul_le_mul_right (5*h+6) ln
      have v3 := Nat.mul_le_mul_right (5*h+8) (Nat.pow_le_pow_left (Nat.succ_le_succ size1) 2)
      have v4 := Nat.mul_le_mul size1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (5*h+6) ls) 2) 1)
      have v5 := Nat.mul_le_mul ln (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (5*h+6) size2) 1) 1)
      have v6 := Nat.mul_le_mul_right (h+2) ls
      have v7 := Nat.mul_le_mul_right (h+2) size2
      dsimp [score] at *
      nlinarith only [time,ac,bc,cc,dc,ec,cost1,cost2,v1,v2,v3,v4,v5,v6,v7,
        Nat.zero_le (n*n*h),Nat.zero_le (n*h),Nat.zero_le (n*n),Nat.zero_le n,Nat.zero_le h]

end MostLikelyDelaunay.GridPeelListBits
