-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerCanonical

namespace MostLikelyDelaunay.GridInsertion.RankTape

open FaceCost FaceCost.Code BitArithmeticWords

abbrev Row := ℚ × (ℚ × (ℚ × ℚ))
abbrev Tape := ℚ × List Row
abbrev Instr := ℚ × (ℚ × ℚ)

def row (s : State (Fin n)) (v : Fin n) : Row := (v.val,s.x v,s.y v,s.birth v)
def tape (s : State (Fin n)) : Tape := (s.time,List.ofFn (row s))
def instruction (p : Step (Fin n)) : Instr := (p.vertex.val,p.left.val,p.right.val)

def fetch : Code (ℚ × List Row) Row :=
  optionC (findWith sndC (eqQ (left fstC) (left sndC))) (constC (0,0,0,0)) sndC

theorem fetch_row (s : State (Fin n)) (v : Fin n) :
    fetch.val ((v.val:ℚ),(tape s).2)=row s v := by
  let ys := (tape s).2
  let test := findWith (sndC : Code (ℚ×List Row) _) (eqQ (left fstC) (left sndC))
  have hit := findWith_val (sndC : Code (ℚ×List Row) _) (eqQ (left fstC) (left sndC)) ((v.val:ℚ),ys)
  have mem : row s v∈ys := List.mem_ofFn.mpr ⟨v,rfl⟩
  have found : ys.find? (fun z : Row => decide ((v.val:ℚ)=z.1))=some (row s v) := by
    cases hf : ys.find? (fun z : Row => decide ((v.val:ℚ)=z.1)) with
    | none => have := List.find?_eq_none.mp hf _ mem; simp [row] at this
    | some w =>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some hf)
      have h := List.find?_some (p:=fun z : Row => decide ((v.val:ℚ)=z.1)) hf
      change decide ((v.val:ℚ)=i.val)=true at h
      have eq : v=i := Fin.ext (by exact_mod_cast of_decide_eq_true h)
      rw [eq]
  have win : test.val ((v.val:ℚ),ys)=some (row s v) := hit.trans found
  unfold fetch; dsimp only [optionC]
  dsimp only [test,ys] at win
  rw [win]; rfl

abbrev In := Tape × Instr

def changed [Width α] (same : Code α Bool) (anchor curr : Code α ℚ) : Code α ℚ :=
  ifC same (add anchor (constC 1)) (ifC (ltQ anchor curr) (add curr (constC 1)) curr)

def updateRow : Code (In × Row) Row :=
  let instr := right fstC
  let table := right (left fstC)
  let clock := left (left fstC)
  let anchorX := compose fetch (pair (left (right instr)) table)
  let anchorY := compose fetch (pair (right (right instr)) table)
  let key := left sndC
  let same := eqQ key (left instr)
  let old := right sndC
  pair key (pair (changed same (left (right anchorX)) (left old))
    (pair (changed same (left (right (right anchorY))) (left (right old))) (ifC same clock (right (right old)))))

def advance : Code In Tape := pair (add (left fstC) (constC 1)) (mapWith (right fstC) updateRow)

theorem updated (s : State (Fin n)) (p : Step (Fin n)) (v : Fin n) :
    updateRow.val ((tape s,instruction p),row s v)=row (s.grow p) v := by
  let X := fetch.val ((p.left.val:ℚ),(tape s).2)
  let Y := fetch.val ((p.right.val:ℚ),(tape s).2)
  have hx : X=row s p.left := fetch_row ..
  have hy : Y=row s p.right := fetch_row ..
  change ((v.val:ℚ),(if decide ((v.val:ℚ)=p.vertex.val) then X.2.1+1 else
    if decide (X.2.1<(s.x v:ℚ)) then (s.x v:ℚ)+1 else (s.x v:ℚ)),
    (if decide ((v.val:ℚ)=p.vertex.val) then Y.2.2.1+1 else
    if decide (Y.2.2.1<(s.y v:ℚ)) then (s.y v:ℚ)+1 else (s.y v:ℚ)),
    (if decide ((v.val:ℚ)=p.vertex.val) then (s.time:ℚ) else (s.birth v:ℚ)))=_
  rw [hx,hy]
  by_cases eq : v=p.vertex
  · subst v; simp [row,State.grow,place]
  · have de : v.val≠p.vertex.val := fun h => eq (Fin.ext h)
    by_cases a : s.x p.left<s.x v <;> by_cases b : s.y p.right<s.y v <;>
      simp [row,State.grow,place,insertAfter,eq,de,a,b]

theorem advance_value (s : State (Fin n)) (p : Step (Fin n)) :
    advance.val (tape s,instruction p)=tape (s.grow p) := by
  change ((s.time:ℚ)+1,(List.ofFn (row s)).map (fun v => updateRow.val ((tape s,instruction p),v)))=_
  rw [List.map_ofFn]
  apply Prod.ext
  · simp [tape,State.grow]
  · exact congrArg List.ofFn (funext (updated s p))

def run (a : Tape) : List Instr → Meter Tape
  | [] => ⟨a,1⟩
  | p::ps =>
    let q := (a,p)
    let tail := run (advance.val q) ps
    ⟨tail.val,advance.cost q+tail.cost+1⟩

theorem run_value (s : State (Fin n)) (ps : List (Step (Fin n))) :
    (run (tape s) (ps.map instruction)).val=tape (State.build s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change (run (advance.val (tape s,instruction p)) (ps.map instruction)).val=_
    rw [advance_value]; exact ih _

def low (s : State (Fin n)) := ∀ v,s.x v<s.time ∧ s.y v<s.time ∧ s.birth v<s.time

theorem low_init (a b : Fin n) : low (State.init a b) := by
  intro v; change (if v=b then 1 else 0)<2 ∧ (if v=a then 1 else 0)<2 ∧ 0<2
  split <;> split <;> decide

theorem low_step (s : State (Fin n)) (p : Step (Fin n)) (h : low s) : low (s.grow p) := by
  intro v
  have X := (h p.left).1; have Y := (h p.right).2.1; have V := h v
  by_cases E:v=p.vertex
  · simp [State.grow,place,E]; omega
  · by_cases A:s.x p.left<s.x v <;> by_cases B:s.y p.right<s.y v <;>
      simp [State.grow,place,E,insertAfter,A,B] <;> omega

theorem nat_width (a : ℕ) : width (a:ℚ)≤a+2 := by
  change (RationalClearance.height (a:ℚ)).log2+1≤_
  simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  have := Nat.log2_le_self (max a 1); omega

def tapeBound (B : ℕ) := 20*(B+1)^2+20

theorem input_width {s : State (Fin n)} (p : Step (Fin n)) (h : low s) (B : ℕ) (hn : n≤B) (ht : s.time≤B) :
    width (tape s,instruction p)≤tapeBound B := by
  have bound (v : Fin n) : width (row s v)≤4*B+11 := by
    have a := nat_width v.val; have b := nat_width (s.x v); have c := nat_width (s.y v)
    have d := nat_width (s.birth v); have z := v.isLt; have := h v
    change width (v.val:ℚ)+(width (s.x v:ℚ)+(width (s.y v:ℚ)+width (s.birth v:ℚ)+1)+1)+1≤_
    omega
  have list := listWidth_bound (List.ofFn (row s)) (4*B+11) (by
    intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact bound i)
  simp only [List.length_ofFn] at list
  have sl := nat_width s.time
  have l := nat_width p.left.val; have r := nat_width p.right.val; have z := nat_width p.vertex.val
  have zs := p.vertex.isLt; have ls := p.left.isLt; have rs := p.right.isLt
  have instBound : width (instruction p)≤3*B+8 := by
    change width (p.vertex.val:ℚ)+(width (p.left.val:ℚ)+width (p.right.val:ℚ)+1)+1≤_
    omega
  change width (s.time:ℚ)+width (List.ofFn (row s))+1+width (instruction p)+1≤_
  have boundList := list.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
  unfold tapeBound; nlinarith only [boundList,sl,ht,instBound,Nat.zero_le B,Nat.zero_le (B*B)]

theorem run_time (s : State (Fin n)) (ps : List (Step (Fin n))) (B : ℕ)
    (h : low s) (nB : n≤B) (cap : s.time+ps.length≤B) :
    (run (tape s) (ps.map instruction)).cost≤1+ps.length*(advance.cap.atN (tapeBound B)+1) := by
  induction ps generalizing s with
  | nil => simp [run]
  | cons p ps ih =>
    have next : (s.grow p).time+ps.length≤B := by change s.time+1+ps.length≤_; simp only [List.length_cons] at cap; omega
    have ret := ih (s.grow p) (low_step s p h) next
    have bounded := (advance.valid (tape s,instruction p)).trans (advance.cap.monotone (input_width p h B nB (by omega)))
    change advance.cost (tape s,instruction p)+(run (advance.val (tape s,instruction p)) (ps.map instruction)).cost+1≤_
    rw [advance_value]; simp only [List.length_cons,Nat.add_mul,one_mul]; omega

end MostLikelyDelaunay.GridInsertion.RankTape
