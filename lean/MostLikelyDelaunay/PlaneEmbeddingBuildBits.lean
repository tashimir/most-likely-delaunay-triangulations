-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingKeys
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MostLikelyDelaunay.PlaneEmbeddingBuildBits

open BitArithmeticWords PlaneEmbeddingSplice PlaneEmbeddingForest GridForest

def slot (n : ℕ) := 16*(n+2)^2

def joinRun (e : Port n) : Option (Component n) → Option (Component n) → Meter (Option (Component n))
  | some P,some Q =>
    let l:=PlaneEmbeddingSpliceBits.cutRun e P
    let r:=PlaneEmbeddingSpliceBits.cutRun e.swap Q
    ⟨(do let x←l.val; let y←r.val; pure (x,y)),l.cost+r.cost+2*slot n+6⟩
  | _,_ => ⟨none,2⟩

theorem join_spec (e : Port n) (L R : Option (Component n)) : (joinRun e L R).val=(do
    let P←L; let Q←R; join e e.swap P Q) := by
  cases L <;> cases R <;> simp [joinRun,join,(PlaneEmbeddingSpliceBits.cut_specification ..).1]

theorem join_limit (es T : Edges (Fin n)) (e : Port n) (F : Forest T) :
    let p:=build (seed es) T
    (joinRun e p[e.1] p[e.2]).cost ≤ 550*(n+2)^3 := by
  let p:=build (seed es) T
  change (joinRun e p[e.1] p[e.2]).cost ≤ _
  cases a : p[e.1] with
  | none => cases h : p[e.2] <;> simp [joinRun] <;> ring_nf <;> omega
  | some L =>
    cases b : p[e.2] with
    | none => simp [joinRun];ring_nf;omega
    | some R =>
      have l := PlaneEmbeddingSpliceBits.any_cut_bits es T e.1 L e F a
      have r := PlaneEmbeddingSpliceBits.any_cut_bits es T e.2 R e.swap F b
      simp only [joinRun,slot]; ring_nf at l r ⊢;omega

def row (rs : Edges (Fin n)) (e : Port n) (v : Fin n) (merged old : Option (Component n)) :
    Meter (Option (Component n)) :=
  let a:=PlaneEmbeddingKeys.walk e.1 rs
  let b:=PlaneEmbeddingKeys.walk e.2 rs
  let c:=PlaneEmbeddingKeys.walk v rs
  let ca:=PlaneEmbeddingSpliceBits.compare c.val a.val
  let cb:=PlaneEmbeddingSpliceBits.compare c.val b.val
  ⟨if ca.val || cb.val then merged else old,a.cost+b.cost+c.cost+ca.cost+cb.cost+(n+2)*slot n+8⟩

theorem row_spec (rs : Edges (Fin n)) (e : Port n) (v : Fin n) (new old : Option (Component n)) :
    (row rs e v new old).val=(if representative rs v=representative rs e.1 ∨ representative rs v=representative rs e.2 then new else old) ∧
    (row rs e v new old).cost≤(rs.length+1)*(18*n+27)+40*(n+2)^3 := by
  have a:=PlaneEmbeddingKeys.walk_spec e.1 rs
  have b:=PlaneEmbeddingKeys.walk_spec e.2 rs
  have c:=PlaneEmbeddingKeys.walk_spec v rs
  have ca:=PlaneEmbeddingSpliceBits.compare_spec (PlaneEmbeddingKeys.walk v rs).val (PlaneEmbeddingKeys.walk e.1 rs).val
  have cb:=PlaneEmbeddingSpliceBits.compare_spec (PlaneEmbeddingKeys.walk v rs).val (PlaneEmbeddingKeys.walk e.2 rs).val
  constructor
  · simp only [row,ca.1,cb.1,Bool.or_eq_true,decide_eq_true_eq]
    rw [a.1,b.1,c.1]
  · simp only [row,slot];nlinarith [a.2,b.2,c.2,ca.2,cb.2]

def seedBudget (n m : ℕ) := 100*(n+2)^2*(m+2)^2

def run (whole : Edges (Fin n)) : Edges (Fin n) → Meter (Vector (Option (Component n)) n)
  | [] => ⟨Vector.ofFn (fun v => some (seed whole v)),seedBudget n whole.length⟩
  | e::T =>
    let p:=run whole T
    let rs:=PlaneEmbeddingKeys.split T
    let merge:=joinRun e p.val[e.1] p.val[e.2]
    let entries:=Vector.ofFn (fun v => row rs.val.rules e v merge.val p.val[v])
    ⟨entries.map Meter.val,p.cost+rs.cost+merge.cost+
      (∑ v : Fin n,(entries[v.val]).cost)+(2*n+5)*slot n⟩

theorem run_value (whole T : Edges (Fin n)) : (run whole T).val=build (seed whole) T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    ext i hi
    simp [run,build,ih,(PlaneEmbeddingKeys.split_spec T).1,join_spec,(row_spec ..).1,key]
    rfl

def stepBudget (n m : ℕ) := 1000*(n+2)^4*(m+2)^2

theorem run_limit (es T : Edges (Fin n)) (F : Forest T) :
    (run es T).cost≤seedBudget n es.length+T.length*stepBudget n T.length := by
  induction F with
  | nil => simp [run]
  | join e T _F apart ih =>
    let p:=run es T
    let rs:=PlaneEmbeddingKeys.split T
    let z:=joinRun e p.val[e.1] p.val[e.2]
    let M:=T.length
    let entries:=Vector.ofFn (fun v : Fin n => row rs.val.rules e v z.val p.val[v])
    have rsTime := (PlaneEmbeddingKeys.split_spec T).2.2
    have rsLen := (PlaneEmbeddingKeys.split_spec T).2.1
    have j : z.cost≤550*(n+2)^3 := by
      dsimp only [z,p];rw [run_value];exact join_limit es T e _F
    have single (v : Fin n) : entries[v.val].cost≤(M+1)*(18*n+27)+40*(n+2)^3 := by
      have a := (row_spec rs.val.rules e v z.val p.val[v]).2
      have inc:=Nat.mul_le_mul_right (18*n+27) (Nat.succ_le_succ rsLen)
      have val : entries[v.val]=row rs.val.rules e v z.val p.val[v] := by simp [entries]
      rw [val];exact a.trans (Nat.add_le_add_right inc _)
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => single v)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    change p.cost+rs.cost+z.cost+(∑ v : Fin n, entries[v.val].cost)+(2*n+5)*slot n ≤
      seedBudget n es.length+(M+1)*stepBudget n (M+1)
    change p.cost≤seedBudget n es.length+M*stepBudget n M at ih
    change rs.cost≤(M+1)^2*(30*n+50) at rsTime
    simp only [stepBudget,slot] at ih ⊢
    ring_nf at sum j ih rsTime ⊢
    omega

end MostLikelyDelaunay.PlaneEmbeddingBuildBits
