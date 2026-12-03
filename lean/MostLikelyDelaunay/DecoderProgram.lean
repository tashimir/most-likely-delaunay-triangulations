-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DecoderBits

namespace MostLikelyDelaunay.DecoderProgram

open BitArithmeticWords DecoderBits

abbrev Quartet := Fin 4 → ℕ
structure Row where
  name : ℕ
  marked : Quartet
  cycle : List Quartet

structure Block where
  rows : List Row
  bridges : List Quartet

def all (f : α → Meter Bool) : List α → Meter Bool
  | [] => ⟨true,1⟩
  | x::xs => let a:=f x; let b:=all f xs; ⟨a.val && b.val,a.cost+b.cost+1⟩

theorem all_spec (f : α→Meter Bool) (xs : List α) (H : ℕ) (bound : ∀ x∈xs,(f x).cost≤H) :
    (all f xs).val=xs.all (fun a => (f a).val) ∧ (all f xs).cost≤1+xs.length*(H+1) := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    obtain ⟨a,b⟩:=ih (fun q h => bound _ (.tail _ h))
    have c:=bound _ List.mem_cons_self
    exact ⟨by simp [all,a],by dsimp only [all]; rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega⟩

def rows (w : ℕ) (fs : List Face) : List Row→Meter (Bool × List ℕ)
  | [] => ⟨(true,[]),1⟩
  | r::rs =>
    let z:=sign w fs r.marked
    let same:=all (fun q => let a:=sign w fs q; ⟨a.val==z.val,a.cost+2⟩) r.cycle
    let tail:=rows w fs rs
    ⟨(z.val.isSome && same.val && tail.val.1,if z.val==some true then r.name::tail.val.2 else tail.val.2),
      z.cost+same.cost+tail.cost+w+6⟩

def selected (read : Quartet→Option Bool) (rs : List Row) :=
  (rs.filter fun r => read r.marked==some true).map Row.name

def aligned (read : Quartet→Option Bool) (rs : List Row) :=
  rs.all fun r => (read r.marked).isSome && r.cycle.all fun q => read q==read r.marked

def size (rs : List Row) := (rs.map fun r => r.cycle.length+1).sum

theorem rows_spec (w : ℕ) (fs : List Face) (read : Quartet→Option Bool) (P : ℕ)
    (rs : List Row) (valid : ∀ r∈rs, ∀ q∈r.marked::r.cycle,(sign w fs q).val=read q ∧ (sign w fs q).cost≤P) :
    (rows w fs rs).val=(aligned read rs,selected read rs) ∧
    (rows w fs rs).cost≤1+size rs*(P+w+10) := by
  induction rs with
  | nil => simp [rows,aligned,selected,size]
  | cons r rs ih =>
    obtain ⟨a,b⟩:=ih (fun q h => valid q (.tail _ h))
    let z:=sign w fs r.marked
    let check (q : Quartet) : Meter Bool:=let c:=sign w fs q; ⟨c.val==z.val,c.cost+2⟩
    have ⟨mz,mk⟩:=valid r List.mem_cons_self r.marked List.mem_cons_self
    obtain ⟨ok,cost⟩:=all_spec check r.cycle (P+2) (fun q h => Nat.add_le_add_right (valid _ (.head _) _ (.tail _ h)).2 2)
    have good : (all check r.cycle).val = r.cycle.all (fun q=>read q==read r.marked) := by
      rw [ok,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      have eq (q) (h : q∈r.cycle) : (check q).val=(read q==read r.marked) := by
        dsimp only [check,z]; rw [mz,(valid r (.head _) q (.tail _ h)).1]
      exact ⟨fun h q m => (eq q m).symm.trans (h q m),fun h q m => (eq q m).trans (h q m)⟩
    refine ⟨?_,?_⟩
    · change ((z.val.isSome && (all check r.cycle).val && (rows w fs rs).val.1),_) = _
      rw [good,show z.val=read r.marked from mz,a]
      cases e : read r.marked <;> simp [aligned,selected,e,List.filter_cons]
      split <;> simp_all
    · change z.cost+(all check r.cycle).cost+(rows w fs rs).cost+w+6≤1+size (r::rs)*(P+w+10)
      change z.cost≤P at mk
      change _ ≤ 1+(r.cycle.length+1+size rs)*(P+w+10)
      have extra : r.cycle.length*(P+2+1) ≤ r.cycle.length*(P+w+10) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

def edges (w : ℕ) (verts : List ℕ) := all (fun e : ℕ × ℕ =>
  let a:=GridSparseLabelBits.seek w e.1 verts
  let b:=GridSparseLabelBits.seek w e.2 verts
  ⟨!(a.val.2 && b.val.2),a.cost+b.cost+2⟩)

def runBlock (w : ℕ) (fs : List Face) (es : List (ℕ×ℕ)) (b : Block) : Meter (Option (List ℕ)) :=
  let r:=rows w fs b.rows
  let doneB:=all (fun q => let s:=sign w fs q; ⟨s.val.isSome,s.cost+1⟩) b.bridges
  let independent:=edges w r.val.2 es
  ⟨if r.val.1 && doneB.val && independent.val then some r.val.2 else none,r.cost+doneB.cost+independent.cost+4⟩

def longer : List ℕ → List ℕ → Meter Bool
  | _,[] => ⟨true,1⟩
  | [],_::_ => ⟨false,1⟩
  | _::xs,_::ys => let r:=longer xs ys; ⟨r.val,r.cost+1⟩

theorem longer_spec (xs ys : List ℕ) : (longer xs ys).val=decide (ys.length≤xs.length) ∧ (longer xs ys).cost≤xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [longer]
  | cons x xs ih =>
    cases ys with
    | nil => simp [longer]
    | cons y ys =>
      have ⟨val,bd⟩:=ih ys; exact ⟨by simpa [longer] using val,by dsimp only [longer]; simp only [List.length_cons]; omega⟩

def run (w : ℕ) (fs : List Face) (es : List (ℕ×ℕ)) : List Block → Meter (List ℕ)
  | [] => ⟨[],1⟩
  | b::bs =>
    let h:=runBlock w fs es b
    let r:=run w fs es bs
    match h.val with
    | none => ⟨r.val,h.cost+r.cost+1⟩
    | some g => let cmp:=longer g r.val; ⟨if cmp.val then g else r.val,h.cost+r.cost+cmp.cost+1⟩

end MostLikelyDelaunay.DecoderProgram
