-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.FrontDictionary

namespace MostLikelyDelaunay.FrontEndpoint
open WordMachine

private def reverseRule {s : ℕ} (i : Rule s) : Rule s :=
  ⟨i.state,i.readR,i.readX,i.readW,i.next,i.r,i.x,i.w,i.emit⟩
private def reverseInputs {s : ℕ} (c : Config s) : Config s :=
  ⟨c.state,c.r,c.x,c.w,c.outRev⟩

def switch (p : Machine) : Machine := ⟨p.states,p.rules.map reverseRule,p.exponent⟩

private theorem rows {s : ℕ} (ls : List (Rule s)) (c : Config s) :
    (ls.map reverseRule).find? (reverseInputs c).matches =
      (ls.find? c.matches).map reverseRule := by
  rw [List.find?_map]
  have h : (reverseInputs c).matches ∘ reverseRule = c.matches := by
    funext i; simp only [Function.comp_apply,Config.matches,reverseInputs,reverseRule]
    ac_rfl
  rw [h]

private def runValue {s : ℕ} (rs : List (Rule s)) : List Unit→Config s→Word
  | [],c=>c.outRev
  | _::fuel,c=>match rs.find? c.matches with
    | none=>c.outRev
    | some row=>runValue rs fuel (c.next row)

private theorem value (p : Machine) (fu : List Unit) (c : Config p.states) :
    (simulate p fu c).val=runValue p.rules fu c := by
  induction fu generalizing c with
  | nil=>rfl
  | cons a xs ih=>
    cases h : p.rules.find? c.matches with
    | none=>simp [simulate,runValue,h]
    | some row=>simpa [simulate,runValue,h] using ih (c.next row)

private theorem reversed_value {s : ℕ} (rs : List (Rule s)) (fuel : List Unit) (c : Config s) :
    runValue (rs.map reverseRule) fuel (reverseInputs c)=runValue rs fuel c := by
  induction fuel generalizing c with
  | nil=>rfl
  | cons a xs ih=>
    rw [runValue,runValue,rows]
    cases h:rs.find? c.matches with
    | none=>rfl
    | some row=>exact ih (c.next row)

theorem switch_exact (p : Machine) (x r : Word) :
    (execute (switch p) x r).val=(execute p r x).val := by
  change (simulate (switch p) (clock (base x r) p.exponent).val (reverseInputs (start p r x))).val.reverse=_
  rw [value,show base x r=base r x by simp [base,Nat.add_comm]]
  change (runValue (p.rules.map reverseRule) _ (reverseInputs (start p r x))).reverse=(simulate p _ _).val.reverse
  rw [reversed_value,value]

def machine := Compose.machine FrontDictionary.sparseNames (switch FrontRank.machine)

theorem lookup_from_edges (x : Word) (v : ℕ) :
    let ns := GridSparseLabels.names (ClassesEncoding.decode x).val.1
    (execute machine x v.bits).val=List.replicate (ns.idxOf v) true ++ [decide (v∈ns)] := by
  rw [machine,Compose.exact_result,FrontDictionary.names_from_edges,switch_exact,FrontRank.execute_names]

theorem edge_label (x : Word) (v : ℕ) (h : v∈GridSparseLabels.names (ClassesEncoding.decode x).val.1) :
    (execute machine x v.bits).val =
      List.replicate (GridSparseLabels.index (ClassesEncoding.decode x).val.1 v h).val true ++ [true] := by
  rw [lookup_from_edges]
  simp [h,GridSparseLabels.index]

end MostLikelyDelaunay.FrontEndpoint
