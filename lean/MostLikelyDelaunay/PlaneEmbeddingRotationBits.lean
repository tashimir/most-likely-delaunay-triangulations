-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingCost
import MostLikelyDelaunay.PlaneEmbeddingProducer

namespace MostLikelyDelaunay.PlaneEmbeddingRotationBits

open BitArithmeticWords PlaneEmbeddingSplice PlaneEmbeddingSpliceBits PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingXor PlaneEmbeddingProducer GridEdgeListProducer GridForest

def unit (n : ℕ) := 64*(n+2)

def rows (x : Row (n+1)) (p : ℕ) : Branch (Fin n) (Port n) → Meter Rotation
  | .tip _ => ⟨[],unit n⟩
  | .node v l r =>
    let a := rows x v.val l
    let b := rows x v.val r
    let ns := if readBit _ x v.castSucc then [p,peer r,peer l] else [p,peer l,peer r]
    ⟨(v.val,ns)::(a.val++b.val),a.cost+b.cost+unit n*(tokens l+tokens r+1)⟩

theorem rows_spec (x : Row (n+1)) (p : ℕ) (b : Branch (Fin n) (Port n)) :
    (rows x p b).val=orders x p b ∧ (rows x p b).cost≤unit n*(tokens b)^2 := by
  induction b generalizing p with
  | tip => simp [rows,orders,tokens]
  | node v l r hl hr =>
    obtain ⟨le,lcost⟩:=hl v.val
    obtain ⟨re,rcost⟩:=hr v.val
    refine ⟨by simp [rows,orders,le,re],?_⟩
    dsimp only [rows,tokens]
    nlinarith [lcost,rcost,Nat.zero_le (unit n*tokens l*tokens r)]

def outputRows (P : Component n) (x : Row (n+1)) : Meter Rotation :=
  let a:=rows x (peer P.2) P.1
  let b:=rows x (peer P.1) P.2
  ⟨a.val++b.val,a.cost+b.cost+unit n*(tokens P.1+tokens P.2)⟩

theorem output_value (P : Component n) (x : Row (n+1)) : (outputRows P x).val=output x P := by
  simp [outputRows,output,(rows_spec ..).1]

theorem output_cost (es : Edges (Fin n)) (v : Fin n) (P : Component n) (hp : (blocks es)[v]=some P)
    (x : Row (n+1)) : (outputRows P x).cost≤unit n*(2*n+4)^2 := by
  have k:=PlaneEmbeddingSize.component_size es v P hp
  simp only [nodes,Multiset.card_add] at k
  have a:=(rows_spec x (peer P.2) P.1).2
  have b:=(rows_spec x (peer P.1) P.2).2
  have sum : tokens P.1+tokens P.2≤2*n+2 := by rw [token_count,token_count];omega
  dsimp only [outputRows]
  calc _ ≤ unit n*(tokens P.1+tokens P.2+1)^2 := by
          nlinarith [a,b,Nat.zero_le (unit n*tokens P.1*tokens P.2)]
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

def retained (es : Edges (Fin n)) (v : Fin n) : Meter (Option (Component n × Row (n+1))) :=
  let f:=PlaneEmbeddingKeys.split es
  let blocks:=PlaneEmbeddingBuildBits.run es f.val.tree
  let cut:=PlaneEmbeddingCost.chooseEdges f.val.rules v f.val.chords
  let start:=f.cost+blocks.cost+cut.cost+(n+2)*PlaneEmbeddingBuildBits.slot n+4
  match blocks.val[v] with
  | none => ⟨none,start⟩
  | some P =>
    let q:=PlaneEmbeddingLookupBits.list P cut.val
    let rows:=PlaneEmbeddingMatrixBits.assemble (rooted P) q.val
    let flips:=solve (n+1) rows.val
    ⟨some (P,flips.val),start+q.cost+rows.cost+flips.cost⟩

theorem retained_cost (es : Edges (Fin n)) (v : Fin n) :
    (retained es v).cost=(PlaneEmbeddingCost.run es v).cost := by
  dsimp only [retained,PlaneEmbeddingCost.run]
  cases (PlaneEmbeddingBuildBits.run es (PlaneEmbeddingKeys.split es).val.tree).val[v] <;> rfl

private theorem retained_tree (es : Edges (Fin n)) (v : Fin n) :
    (PlaneEmbeddingBuildBits.run es (PlaneEmbeddingKeys.split es).val.tree).val[v]=(blocks es)[v] := by
  simp only [(PlaneEmbeddingKeys.split_spec es).1,PlaneEmbeddingBuildBits.run_value,blocks]

theorem retained_value (es : Edges (Fin n)) (v : Fin n) :
    (retained es v).val=((blocks es)[v]).map (fun P =>
      (P,(solve (n+1) (matrix (rooted P) (terminalPairs P es v))).val)) := by
  have old:=PlaneEmbeddingCost.result es v
  dsimp only [PlaneEmbeddingCost.run] at old
  dsimp only [retained]
  rw [retained_tree es v] at old ⊢
  cases h : (blocks es)[v] with
  | none => rfl
  | some P => simpa [h] using congrArg (fun z : Row (n+1) => some (P,z)) (Option.some.inj (by simpa only [h,Option.map_some] using old))

def run (es : Edges (Fin n)) (v : Fin n) : Meter (Option Rotation) :=
  let r:=retained es v
  match r.val with
  | none => ⟨none,r.cost+1⟩
  | some (P,x) => let w:=outputRows P x; ⟨some w.val,r.cost+w.cost+1⟩

def budget (n m : ℕ) := PlaneEmbeddingCost.budget n m+unit n*(2*n+4)^2+1

theorem exact_output (es : Edges (Fin n)) (v : Fin n) : (run es v).val=rotation es v := by
  dsimp only [run,rotation]
  rw [retained_value]
  cases h : (blocks es)[v] with
  | none => rfl
  | some P => simp [output_value,output]

theorem input_bound (es : Edges (Fin n)) (v : Fin n) (cubic : ∀ u,(atVertex es u).length=3) :
    (run es v).cost≤budget (2*es.length) es.length := by
  have initial : (retained es v).cost≤PlaneEmbeddingCost.budget (2*es.length) es.length := by
    rw [retained_cost];exact PlaneEmbeddingCost.input_bound es v cubic
  have hs:=PlaneEmbeddingHandshake.input_size es cubic
  have nle : n≤2*es.length := by omega
  dsimp only [run,budget]
  rw [retained_value]
  cases h : (blocks es)[v] with
  | none => dsimp;omega
  | some P =>
    dsimp only [Option.map_some]
    have post := output_cost es v P h (solve (n+1) (matrix (rooted P) (terminalPairs P es v))).val
    have lim : unit n*(2*n+4)^2 ≤ unit (2*es.length)*(2*(2*es.length)+4)^2 := by unfold unit;gcongr
    omega

end MostLikelyDelaunay.PlaneEmbeddingRotationBits
