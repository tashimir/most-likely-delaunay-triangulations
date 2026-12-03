-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskLabelTape
import MostLikelyDelaunay.GridCollarScanBits

namespace MostLikelyDelaunay.GridNamedCoordinateBits
open FaceCost FaceCost.Code BitArithmeticWords GridInsertion GridRealizer
  GridInsertion.RankTape GridDiskLabelTape GridEdgeListProducer

def small (s : State ℕ) := ∀ v,s.x v<s.time ∧ s.y v<s.time ∧ s.birth v<s.time

theorem startSmall (a b : ℕ) : small (State.init a b) := by
  intro v
  change (if v=b then 1 else 0)<2 ∧ (if v=a then 1 else 0)<2 ∧ 0<2
  split <;> split <;> decide

theorem growSmall (s : State ℕ) (p : Step ℕ) (prior : small s) : small (s.grow p) := by
  intro v
  have X:=(prior p.left).1
  have Y:=(prior p.right).2.1
  have V:=prior v
  by_cases eq : v=p.vertex
  · simp [State.grow,place,eq];omega
  · by_cases l : s.x p.left<s.x v <;> by_cases r : s.y p.right<s.y v <;>
      simp [State.grow,place,eq,l,r,insertAfter] <;> omega

theorem finalSmall (s : State ℕ) (steps : List (Step ℕ)) (prior : small s) :
    small (s.build steps) ∧ (s.build steps).time=s.time+steps.length := by
  induction steps generalizing s with
  | nil => simp [State.build,prior]
  | cons p ps ih =>
    obtain ⟨h,t⟩:=ih (s.grow p) (growSmall _ _ prior)
    refine ⟨h,?_⟩
    change (State.build (s.grow p) ps).time=s.time+(ps.length+1)
    change (State.build (s.grow p) ps).time=s.time+1+ps.length at t;omega

def validNames (active : List ℕ) (B : ℕ) := active.length≤B ∧ ∀ k∈active,k≤B

def validSteps (active : List ℕ) (steps : List (Step ℕ)) :=
  ∀ p∈steps,p.vertex∈active ∧ p.left∈active ∧ p.right∈active

def workWidth (s : ℕ) := 50*(s+1)^2+100

theorem tape_width {s : State ℕ} {active : List ℕ} {B} (prior : small s) (names : validNames active B) (clock : s.time≤B) :
    width (tapeAt active s)≤20*(B+1)^2+40 := by
  have each (v : ℕ) (hv : v∈active) : width (rowAt s v)≤4*B+11 := by
    have vcap:=names.2 v hv
    have rank:=prior v
    have a:=nat_width v;have b:=nat_width (s.x v);have c:=nat_width (s.y v);have d:=nat_width (s.birth v)
    change width (v:ℚ)+(width (s.x v:ℚ)+(width (s.y v:ℚ)+width (s.birth v:ℚ)+1)+1)+1≤_
    omega
  have l:=listWidth_bound (active.map (rowAt s)) (4*B+11)
    (fun a ha => by obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha;exact each v hv)
  rw [List.length_map] at l
  have total:=l.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ names.1) 1)
  have t:=nat_width s.time
  change width (s.time:ℚ)+width (active.map (rowAt s))+1≤_
  nlinarith only [total,clock,t,Nat.zero_le B,Nat.zero_le (B^2)]

theorem head_width (a b B : ℕ) (active : List ℕ) (names : validNames active B) (al : a≤B) (bl : b≤B) :
    width (((a:ℚ),(b:ℚ)),active.map (fun k : ℕ => (k:ℚ)))≤workWidth B := by
  have l:=listWidth_bound (active.map (fun k : ℕ => (k:ℚ))) (B+2) (fun k hk => by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hk
    exact (nat_width i).trans (Nat.add_le_add_right (names.2 i hi) _))
  rw [List.length_map] at l
  have t:=l.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ names.1) 1)
  change width (a:ℚ)+width (b:ℚ)+1+_+1≤_
  unfold workWidth
  nlinarith only [t,nat_width a,nat_width b,al,bl,Nat.zero_le B,Nat.zero_le (B^2)]

theorem trace_time (s : State ℕ) (steps : List (Step ℕ)) (active : List ℕ) (B : ℕ) (prior : small s)
    (names : validNames active B) (seen : validSteps active steps) (cap : s.time+steps.length≤B) :
    (RankTape.run (tapeAt active s) (steps.map instr)).cost≤1+steps.length*(advance.cap.atN (workWidth B)+1) := by
  induction steps generalizing s with
  | nil => simp [RankTape.run]
  | cons p ps ih =>
    obtain ⟨pv,pl,pr⟩:=seen p List.mem_cons_self
    have clock : s.time≤B := by omega
    have tw:=tape_width prior names clock
    have h₁:=names.2 _ pv;have h₂:=names.2 _ pl;have h₃:=names.2 _ pr
    have inSize : width (tapeAt active s,instr p)≤workWidth B := by
      change width (tapeAt active s)+(width (p.vertex:ℚ)+(width (p.left:ℚ)+width (p.right:ℚ)+1)+1)+1≤_
      unfold workWidth
      nlinarith only [tw,nat_width p.vertex,nat_width p.left,nat_width p.right,h₁,h₂,h₃,Nat.zero_le B,Nat.zero_le (B^2)]
    have adv:=(advance.valid (tapeAt active s,instr p)).trans (advance.cap.monotone inSize)
    have cont:=ih (s.grow p) (growSmall s p prior) (fun q h => seen q (.tail _ h))
      (show (s.grow p).time+ps.length≤B by change s.time+1+ps.length≤_;simp only [List.length_cons] at cap;omega)
    change advance.cost _+(RankTape.run (advance.val (tapeAt active s,instr p)) (ps.map instr)).cost+1≤_
    rw [advance_at active s p pl pr]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega

def wordPoly : P := .plus (.times (.k 50) (powP (.plus .var (.k 1)) 2)) (.k 100)
theorem eval_word (B : ℕ) : wordPoly.atN B=workWidth B := by simp [wordPoly,P.atN,powP_at,workWidth]

def budget : P := .plus (.plus (.comp Pipeline.initial.cap wordPoly)
    (.plus (.k 1) (.times .var (.plus (.comp advance.cap wordPoly) (.k 1)))))
    (.plus (.times (.k 8) (.plus wordPoly (.k 1)))
      (.plus (.k 2) (.times .var (.times (.k 1100) (powP (.plus .var (.k 1)) 2)))))

theorem coords_time (a b B : ℕ) (active : List ℕ) (steps : List (Step ℕ)) (names : validNames active B)
    (al : a≤B) (bl : b≤B) (seen : validSteps active steps) (cap : 2+steps.length≤B) :
    (Pipeline.coords active.length ((a,b),active.map (fun k : ℕ => (k:ℚ))) (steps.map instr)).cost≤budget.atN B := by
  let s:=State.init a b
  have head:=(Pipeline.initial.valid (((a:ℚ),(b:ℚ)),active.map (fun k : ℕ => (k:ℚ)))).trans
    (Pipeline.initial.cap.monotone (head_width a b B active names al bl))
  have r:=trace_time s steps active B (startSmall a b) names seen cap
  have tailBound:=Nat.mul_le_mul_right (advance.cap.atN (workWidth B)+1) (show steps.length≤B by omega)
  have final:=finalSmall s steps (startSmall a b)
  have time : (s.build steps).time≤B := final.2 ▸ cap
  have mem:=(tape_width final.1 names time).trans (show 20*(B+1)^2+40≤workWidth B by unfold workWidth;omega)
  have t:=GridRealizer.table_cost active.length ((tapeAt active (s.build steps)).2.map Pipeline.extract)
  change _ ≤ 2+((tapeAt active (s.build steps)).2.map Pipeline.extract).length*(1100*(active.length+1)^2) at t
  simp only [tapeAt,List.length_map] at t
  have tcap := t.trans (Nat.add_le_add_left (Nat.mul_le_mul names.1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show active.length+1≤B+1 from Nat.succ_le_succ names.1) 2))) 2)
  change (GridRealizer.table active.length ((tapeAt active (s.build steps)).2.map Pipeline.extract)).cost≤
    2+B*(1100*(B+1)^2) at tcap
  unfold Pipeline.coords;dsimp only;rw [GridDiskLabelTape.initial,run_at active s steps (fun p hp => (seen p hp).2)]
  change Pipeline.initial.cost _+(RankTape.run (tapeAt active s) (steps.map instr)).cost+
    8*(width (tapeAt active (s.build steps))+1)+(GridRealizer.table active.length _).cost≤_
  unfold budget;simp only [P.atN,eval_word,powP_at];omega

end MostLikelyDelaunay.GridNamedCoordinateBits
