-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPackingBits
import MostLikelyDelaunay.GridPeelListBits

namespace MostLikelyDelaunay.GridDiskLookupBits
open BitArithmeticWords GridEdgeListProducer GridComponentSeparation GridCollarScanBits

def collect (record : ℕ) (f : α→Meter (Option β)) : List α→Meter (Option (List β))
  | [] => ⟨some [],record+1⟩
  | a::as =>
    let y := f a
    let t := collect record f as
    ⟨do let b ← y.val; let bs ← t.val; return b::bs,y.cost+t.cost+record+1⟩

theorem collect_spec (record C : ℕ) (f : α→Meter (Option β)) (g : α→Option β) (xs : List α)
    (each : ∀ a∈xs,(f a).val=g a ∧ (f a).cost≤C) :
    (collect record f xs).val=xs.mapM g ∧ (collect record f xs).cost≤(xs.length+1)*(C+record+1) := by
  induction xs with
  | nil => simp [collect]
  | cons a as ih =>
    obtain ⟨atA,cost⟩ := each a (.head _)
    obtain ⟨v,t⟩ := ih (fun b hb => each b (.tail _ hb))
    constructor
    · simp only [collect,atA,v,List.mapM_cons]
    · dsimp only [collect]; rw [List.length_cons,Nat.succ_mul];omega

theorem collect_entries (g : α→Option β) (xs : List α) {ys} (done : xs.mapM g=some ys) :
    ys.length=xs.length ∧ ∀ y∈ys,∃ a∈xs,g a=some y := by
  induction xs generalizing ys with
  | nil => simp at done; subst ys; simp
  | cons a as ih =>
    cases e : g a with
    | none => simp [e] at done
    | some b =>
      cases t : as.mapM g with
      | none => simp [e,t] at done
      | some bs =>
        simp [e,t] at done; subst ys
        obtain ⟨len,part⟩ := ih t
        refine ⟨by simp [len],fun y mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl|old
        · exact ⟨a,.head _,e⟩
        · obtain ⟨z,hz,hit⟩ := part y old; exact ⟨z,.tail _ hz,hit⟩

def lookup (w key : ℕ) : Table→Meter (Option Coord)
  | [] => ⟨none,slot w⟩
  | row::c =>
    let same := GridPeelListBits.equal key row.1
    if same.val then ⟨some row.2,same.cost+slot w⟩ else
      let t := lookup w key c; ⟨t.val,same.cost+t.cost+slot w⟩

theorem lookup_spec (w n key : ℕ) (c : Table) (hk : key≤n) (small : ∀ p∈c,p.1≤n) :
    (lookup w key c).val=c.lookup key ∧ (lookup w key c).cost≤(c.length+1)*(5*n+5+slot w) := by
  induction c with
  | nil => simp [lookup]
  | cons p c ih =>
    obtain ⟨val,prev⟩ := ih (fun a ha => small a (.tail _ ha))
    obtain ⟨k,q⟩ := p
    obtain ⟨same,cost⟩ := GridPeelListBits.equal_spec key k
    have hp : k≤n := small (k,q) (.head _)
    rw [List.length_cons,Nat.succ_mul]
    by_cases hit : key=k
    · subst k; simp [lookup,same,List.lookup] at ⊢;omega
    · simp [lookup,same,hit,List.lookup,beq_eq_false_iff_ne.mpr hit,val] at ⊢;omega

theorem key_of_combine (cs : List Table) (n off : ℕ) (fit : ∀ c∈cs,∀ p∈c,p.1≤n) :
    ∀ p∈combine cs off,p.1≤n := by
  intro ⟨k,q⟩ hp
  obtain ⟨i,p,mem,_⟩ := (GridDiskPacked.occurrences cs off k q).1 hp
  exact fit (cs.get i) (cs.get_mem i) (k,p) mem

end MostLikelyDelaunay.GridDiskLookupBits
