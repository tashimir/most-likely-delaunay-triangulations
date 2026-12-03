-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridForestBits
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.PlaneEmbeddingSpliceBits

open PlaneEmbeddingSplice PlaneEmbeddingForest GridForest BitArithmeticWords

def tape (i : Fin n) := List.replicate i.val true

def compare (i j : Fin n) : Meter Bool :=
  let c:=GridForestBits.compare (tape i) (tape j)
  ⟨c.val,c.cost+i.val+j.val+2⟩

theorem compare_spec (i j : Fin n) : (compare i j).val=decide (i=j) ∧ (compare i j).cost≤5*(n+1) := by
  have ⟨ok,tt⟩:=GridForestBits.compare_correct (tape i) (tape j)
  have eq : tape i=tape j ↔ i=j := ⟨fun e => Fin.ext (by simpa [tape] using congrArg List.length e),fun e => e ▸ rfl⟩
  refine ⟨?_,?_⟩
  · simp [compare,ok,eq]
  · simp only [compare]
    change (GridForestBits.compare (tape i) (tape j)).cost <= 3*((tape i).length+1) at tt
    have width : (tape i).length=i.val := by simp [tape]
    rw [width] at tt
    have := i.isLt; have := j.isLt; omega

def checkPorts (a b : Port n) : Meter Bool :=
  let l:=compare a.1 b.1
  let r:=compare a.2 b.2
  ⟨l.val && r.val,l.cost+r.cost+1⟩

theorem checkPorts_spec (a b : Port n) : (checkPorts a b).val=decide (a=b) ∧ (checkPorts a b).cost≤11*(n+1) := by
  obtain ⟨p,t⟩ := compare_spec a.1 b.1
  obtain ⟨q,u⟩ := compare_spec a.2 b.2
  constructor
  · simp [checkPorts,p,q,Prod.ext_iff]
  · dsimp only [checkPorts];omega

def tokens : Branch V D → ℕ
  | .tip _ => 1
  | .node _ a b => 1+tokens a+tokens b

theorem token_count (b : Branch V D) : tokens b=2*(vertices b).card+1 := by
  induction b with
  | tip _ => rfl
  | node v l r hl hr => simp [tokens,vertices,hl,hr];omega

def charge (n total : ℕ) := 16*(n+1)*(total+1)

def rerootRun (d : Port n) : Branch (Fin n) (Port n) → Branch (Fin n) (Port n) → Meter (Option (Branch (Fin n) (Port n)))
  | .tip a,back =>
    let c:=checkPorts d a
    ⟨if c.val then some back else none,c.cost+charge n (1+tokens back)⟩
  | .node v l r,back =>
    let a:=rerootRun d l (.node v r back)
    let localWork:=charge n (tokens (.node v l r)+tokens back)
    match a.val with
    | some x => ⟨some x,a.cost+localWork⟩
    | none =>
      let b:=rerootRun d r (.node v back l)
      ⟨b.val,a.cost+b.cost+localWork⟩

theorem reroot_specification (d : Port n) (b back : Branch (Fin n) (Port n)) :
    (rerootRun d b back).val=reroot d b back ∧
    (rerootRun d b back).cost≤tokens b*(2*charge n (tokens b+tokens back)) := by
  induction b generalizing back with
  | tip a =>
    obtain ⟨h,c⟩ := checkPorts_spec d a
    simp only [rerootRun,reroot,tokens,h,decide_eq_true_eq,one_mul,true_and]
    dsimp only [charge];nlinarith
  | node v l r hl hr =>
    let total:=tokens (.node v l r)+tokens back
    obtain ⟨ha,ca⟩:=hl (.node v r back)
    obtain ⟨hb,cb⟩:=hr (.node v back l)
    have L : tokens l+tokens (.node v r back)=total := by simp [total,tokens];omega
    have R : tokens r+tokens (.node v back l)=total := by simp [total,tokens];omega
    rw [L] at ca
    rw [R] at cb
    cases eq : (rerootRun d l (.node v r back)).val with
    | some x =>
      simp only [rerootRun,eq,reroot,←ha,true_and]
      change (rerootRun d l (.node v r back)).cost+charge n total ≤ (1+tokens l+tokens r)*(2*charge n total)
      have := Nat.zero_le (tokens r*(2*charge n total))
      nlinarith
    | none =>
      simp only [rerootRun,eq,reroot,←ha,hb,true_and]
      change _ ≤ (1+tokens l+tokens r)*(2*charge n total)
      nlinarith

def cutRun (d : Port n) (P : Component n) : Meter (Option (Branch (Fin n) (Port n))) :=
  let a:=rerootRun d P.1 P.2
  match a.val with
  | some x => ⟨some x,a.cost+2⟩
  | none => let b:=rerootRun d P.2 P.1; ⟨b.val,a.cost+b.cost+2⟩

theorem cut_specification (d : Port n) (P : Component n) :
    (cutRun d P).val=cut d P ∧ (cutRun d P).cost≤(tokens P.1+tokens P.2)*(2*charge n (tokens P.1+tokens P.2))+2 := by
  obtain ⟨ha,ca⟩:=reroot_specification d P.1 P.2
  obtain ⟨hb,cb⟩:=reroot_specification d P.2 P.1
  rw [Nat.add_comm (tokens P.2) (tokens P.1)] at cb
  cases h : (rerootRun d P.1 P.2).val with
  | none =>
    simp only [cutRun,cut,h,←ha,hb,Option.orElse_none,true_and]
    nlinarith
  | some z =>
    simp only [cutRun,cut,h,←ha,Option.orElse_some,true_and]
    nlinarith

theorem component_cut_bits (es : Edges (Fin n)) (v : Fin n) (P : Component n) (d : Port n)
    (h : (PlaneEmbeddingInput.blocks es)[v]=some P) : (cutRun d P).cost≤256*(n+2)^3 := by
  have size:=PlaneEmbeddingSize.component_size _ _ _ h
  have t:= (cut_specification d P).2
  simp only [nodes,Multiset.card_add] at size
  simp only [token_count,charge] at t
  have sum : 2*(vertices P.1).card+1+(2*(vertices P.2).card+1)≤2*(n+1) := by omega
  have t' := Nat.mul_le_mul sum (Nat.mul_le_mul_left (2*(16*(n+1))) (Nat.succ_le_succ sum))
  nlinarith

theorem any_cut_bits (whole T : Edges (Fin n)) (v : Fin n) (P : Component n) (d : Port n)
    (forest : Forest T) (h : (build (seed whole) T)[v]=some P) : (cutRun d P).cost≤256*(n+2)^3 := by
  have uniq : (nodes P).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [PlaneEmbeddingSize.vertices_exact _ _ forest v P h z];split <;> decide
  let s : Finset (Fin n):=⟨nodes P,uniq⟩
  have size : (nodes P).card≤n := by simpa [s] using Finset.card_le_univ s
  have t:= (cut_specification d P).2
  simp only [nodes,Multiset.card_add] at size
  simp only [token_count,charge] at t
  have sum : 2*(vertices P.1).card+1+(2*(vertices P.2).card+1)≤2*(n+1) := by omega
  have t' := Nat.mul_le_mul sum (Nat.mul_le_mul_left (2*(16*(n+1))) (Nat.succ_le_succ sum))
  nlinarith

end MostLikelyDelaunay.PlaneEmbeddingSpliceBits
