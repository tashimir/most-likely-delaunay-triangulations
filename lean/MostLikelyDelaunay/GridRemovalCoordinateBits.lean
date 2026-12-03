-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridNamedCoordinateBits

namespace MostLikelyDelaunay.GridRemovalCoordinateBits
open FaceCost FaceCost.Code BitArithmeticWords GridInsertion GridRealizer GridDiskLabelTape
  GridEdgeListProducer GridContourPeeling BitGridInputRestore GridNamedCoordinateBits GridCollarScanBits

def select (w n : ℕ) : List ℕ → List Coord → Meter (List (ℕ×Coord))
  | [],_ => ⟨[],slot w⟩
  | _::_,[] => ⟨[],slot w⟩
  | v::vs,p::ps =>
    let r:=select w n vs ps
    ⟨if v<n then (v,p)::r.val else r.val,r.cost+slot w⟩

theorem select_spec (w n : ℕ) (vs : List ℕ) (ps : List Coord) :
    (select w n vs ps).val=(vs.zip ps).filter (fun p => decide (p.1<n)) ∧
    (select w n vs ps).cost≤(vs.length+1)*slot w := by
  induction vs generalizing ps with
  | nil => simp [select]
  | cons v vs ih =>
    cases ps with
    | nil => refine ⟨rfl,?_⟩;change slot w≤(vs.length+1+1)*slot w;rw [Nat.add_mul,Nat.one_mul];omega
    | cons p ps =>
      obtain ⟨val,cost⟩:=ih ps
      refine ⟨?_,?_⟩
      · simp only [select,List.zip_cons_cons,List.filter_cons,decide_eq_true_eq,val]
      · change (select w n vs ps).cost+slot w≤(vs.length+1+1)*slot w
        rw [Nat.add_mul,Nat.one_mul];omega

def run (B n : ℕ) (d : Arc) (active : List ℕ) (steps : List (Step ℕ)) : Meter (List (ℕ×Coord)) :=
  let w:=4*B+12
  let names:=mapRun w (fun k : ℕ => (⟨(k:ℚ),slot w⟩ : Meter ℚ)) active
  let instructions:=mapRun w (fun p => (⟨instr p,slot w⟩ : Meter RankTape.Instr)) steps
  let xy:=Pipeline.coords active.length ((d.1,d.2),names.val) instructions.val
  let kept:=select w n active xy.val
  ⟨kept.val,names.cost+instructions.cost+xy.cost+kept.cost+slot w⟩

private theorem as_names (xs : List ℕ) :
    (xs.flatMap (fun i : ℕ => [(i:ℚ)])).map id=xs.map (fun i : ℕ => (i:ℚ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,List.singleton_append,List.map_cons,id_eq] using congrArg ((x:ℚ)::·) ih

theorem exact_value (B n : ℕ) (d : Arc) (active : List ℕ) (steps : List (Step ℕ)) :
    (run B n d active steps).val=fromRemovals n d active steps := by
  let w:=4*B+12
  have h:=map_spec w (fun k : ℕ => (⟨(k:ℚ),slot w⟩ : Meter ℚ)) active (slot w) (fun _ _ => Nat.le_refl _)
  have t:=map_spec w (fun p => (⟨instr p,slot w⟩ : Meter RankTape.Instr)) steps (slot w) (fun _ _ => Nat.le_refl _)
  unfold run fromRemovals; dsimp only
  rw [(select_spec ..).1,h.1,t.1]
  apply congrArg (fun labels : List ℚ => (active.zip (Pipeline.coords active.length
    ((d.1,d.2),labels) (steps.map instr)).val).filter (fun p => decide (p.1<n)))
  exact (as_names active).symm

private theorem seen_build (s : State ℕ) (steps : List (Step ℕ)) (v : ℕ) :
    (s.build steps).seen v ↔ s.seen v ∨ ∃ p∈steps,p.vertex=v := by
  induction steps generalizing s with
  | nil => simp [State.build]
  | cons p ps ih =>
    change ((s.grow p).build ps).seen v ↔ _
    rw [ih]
    change (v=p.vertex ∨ s.seen v) ∨ _ ↔ _
    simp only [List.mem_cons,exists_eq_or_imp];aesop

theorem steps_of_shell {d : Arc} {active outer : List ℕ} (out : Certified d.1 d.2 outer)
    (poles : d.1≠d.2) (perm : out.seen.Perm active) :
    d.1∈active ∧ d.2∈active ∧ validSteps active out.steps ∧ 2+out.steps.length=active.length := by
  let s:=State.init d.1 d.2
  obtain ⟨legal,_,_,seen,_,count⟩:=shelling_correct poles out.sound
  have lift (v : ℕ) (h : (s.build out.steps).seen v) : v∈active := perm.mem_iff.mp ((seen v).mp h)
  refine ⟨lift _ ((seen_build ..).2 (.inl (.inl rfl))),lift _ ((seen_build ..).2 (.inl (.inr rfl))),?_,?_⟩
  · intro p hp
    obtain ⟨l,r⟩:=anchors_seen s out.steps (State.base _ _ poles) legal p hp
    exact ⟨lift _ ((seen_build ..).2 (.inr ⟨p,hp,rfl⟩)),lift _ l,lift _ r⟩
  · exact (finalSmall s out.steps (startSmall d.1 d.2)).2.symm.trans (count.trans perm.length_eq)

def readBudget : P := .plus GridNamedCoordinateBits.budget (.times (.k 32768) (powP (.plus .var (.k 2)) 2))

theorem time (B n : ℕ) (d : Arc) (active : List ℕ) (steps : List (Step ℕ)) (names : validNames active B)
    (l : d.1≤B) (r : d.2≤B) (st : validSteps active steps) (len : 2+steps.length≤B) :
    (run B n d active steps).cost≤readBudget.atN B := by
  let w:=4*B+12
  have h:=map_spec w (fun k : ℕ => (⟨(k:ℚ),slot w⟩ : Meter ℚ)) active (slot w) (fun _ _ => Nat.le_refl _)
  have t:=map_spec w (fun p => (⟨instr p,slot w⟩ : Meter RankTape.Instr)) steps (slot w) (fun _ _ => Nat.le_refl _)
  have rank:=coords_time d.1 d.2 B active steps names l r st len
  unfold run;dsimp only
  rw [h.1,t.1]
  have z:=(select_spec w n active (Pipeline.coords active.length
    ((d.1,d.2),active.map (fun k : ℕ => (k:ℚ))) (steps.map instr)).val).2
  have x:=h.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ names.1))
  have y:=t.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (show steps.length≤B by omega)))
  have u:=z.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ names.1))
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add x y) rank) u) (slot w)).trans
  unfold w slot readBudget;simp only [P.atN,powP_at]
  nlinarith only [Nat.zero_le B,Nat.zero_le (B^2)]

theorem certified_time (B n : ℕ) (d : Arc) {active outer : List ℕ} (out : Certified d.1 d.2 outer)
    (names : validNames active B) (poles : d.1≠d.2) (perm : out.seen.Perm active) :
    (run B n d active out.steps).cost≤readBudget.atN B := by
  obtain ⟨l,r,steps,len⟩:=steps_of_shell out poles perm
  exact time B n d active out.steps names (names.2 _ l) (names.2 _ r) steps (len.le.trans names.1)

theorem select_comparison {v n w : ℕ} (name : v<2^w) (limit : n<2^w) :
    (v<n ↔ (ripple true w v n 1).val.2≠1) ∧ (ripple true w v n 1).cost+6*w+8≤slot w := by
  have carry:=(compare_sub w v n name limit).1
  exact ⟨lt_iff_not_ge.trans carry.not.symm,by simp only [ripple_cost,slot];omega⟩

private theorem table_words (k : ℕ) (rows : List RankRow) (p : Coord) (mem : p∈(GridRealizer.table k rows).val) :
    p.1<2^(word k) ∧ p.2<2^(word k) := by
  have scalar (i j : ℕ) : (coordinate k i j).val<2^(word k) :=
    (ripple_digits true (word k) _ _ 1 (by decide)).1
  induction rows with
  | nil => simp [GridRealizer.table] at mem
  | cons row rows ih =>
    rcases List.mem_cons.mp mem with eq|inRest
    · subst p;exact ⟨scalar ..,scalar ..⟩
    · exact ih inRest

theorem select_words {B n : ℕ} (source : Pipeline.Header) (ss : List RankTape.Instr)
    {active : List ℕ} (names : validNames active B) (size : n≤B) :
    n<2^(4*B+12) ∧ (∀ v∈active,v<2^(4*B+12)) ∧
    ∀ p∈(Pipeline.coords active.length source ss).val,p.1<2^(4*B+12) ∧ p.2<2^(4*B+12) := by
  have width : B<2^(4*B+12) := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  refine ⟨size.trans_lt width,fun v hv => (names.2 v hv).trans_lt width,?_⟩
  intro p hp
  obtain ⟨x,y⟩:=table_words active.length _ p hp
  have limit : word active.length≤4*B+12 := by unfold word;have := names.1;omega
  have grow:=Nat.pow_le_pow_right (by decide : 0<2) limit
  exact ⟨x.trans_le grow,y.trans_le grow⟩

end MostLikelyDelaunay.GridRemovalCoordinateBits
