-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.CellsRows

namespace MostLikelyDelaunay.Cells
open GridCurves FaceCost FaceCost.Code CellsTranslate SingleConstruction GridEdgeListProducer
open GridSparseLabelBits BitArithmeticWords Enumerated

open scoped CounterTable

set_option maxHeartbeats 800000
attribute [local irreducible] CompletionTheorem.algorithm CellsRows.batch Enumerated.table

def completion : Code Row (List Point) where
  val w:=CompletionTheorem.output w.1 w.2
  cost w:=CompletionTheorem.bitTime w.1 w.2
  cap:=.plus (.times (.k 9) CompletionTheorem.algorithm.cap) (.plus (.times (.k 8) .var) (.k 1))
  valid w:=by
    have work:=CompletionTheorem.algorithm.valid w
    have out:=CompletionBudget.output_length (CompletionTheorem.output w.1 w.2)
    have l:=CompletionBudget.output_length w.1
    have r:=CompletionBudget.output_length w.2
    change width (CompletionTheorem.output w.1 w.2)+CompletionTheorem.algorithm.cost w≤_ at work
    change width (CompletionTheorem.output w.1 w.2)+(CompletionBudget.siteBits w.1+CompletionBudget.siteBits w.2+
      8*CompletionTheorem.algorithm.cost w+CompletionBudget.siteBits (CompletionTheorem.output w.1 w.2)+1)≤
      9*CompletionTheorem.algorithm.cap.atN (width w)+(8*(width w.1+width w.2+1)+1)
    omega

abbrev Output := (ℚ × Row) × List Point

def joint : Code (List Tagged) Output :=
  compose (pair idC (compose completion sndC)) (compose (pair fstC translated) (pair radiusCode idC))

theorem joint_value {k : ℕ} (ps cs : Separate.Family k) :
    let r:=Separate.radius ps cs
    let p:=Separate.records r ps
    let c:=Separate.records r cs
    joint.val (tagged ps cs)=(((r:ℚ),(p,c)),CompletionTheorem.output p c) := by
  intro r p c
  change ((radiusCode.val (tagged ps cs),translated.val (radiusCode.val (tagged ps cs),tagged ps cs)),
    completion.val (translated.val (radiusCode.val (tagged ps cs),tagged ps cs)))=_
  simp only [radius_exact,translated_exact];rfl

def prepare (raw : List Arc) (cap : ℕ) : Meter Output :=
  let entries:=CounterTable.entries.val cap
  let rows:=CellsRows.batch raw cap entries
  let ans:=joint.val rows.val
  ⟨ans,CounterTable.entries.cost cap+rows.cost+joint.cost rows.val+width ans+4⟩

theorem evaluated (raw : List Arc) (cap : ℕ) :
    (prepare raw cap).val=(((Separate.radius (p raw cap) (c raw cap):ℚ),(Enumerated.P raw cap,S raw cap)),sites raw cap) := by
  change joint.val (CellsRows.batch raw cap (CounterTable.entries.val cap)).val=_
  rw [CounterTable.entries_value,CellsRows.batch_exact]
  exact joint_value _ _

private theorem covers (rows : List Tagged) :
    CompletionTheorem.bitTime (joint.val rows).1.2.1 (joint.val rows).1.2.2≤joint.cost rows := by
  change completion.cost _≤ _
  unfold joint Code.compose Code.pair
  dsimp only [Code.idC,Code.sndC,Code.fstC,Function.comp_apply,id_eq]
  omega

theorem certified : ∃ H : FaceCost.P, ∀ raw : List Arc, ∀ cap : ℕ,
    Degree raw → Simple raw → Planar raw →
    width (prepare raw cap).val+(prepare raw cap).cost+
    CompletionTheorem.bitTime (P raw cap) (S raw cap)≤H.atN (inputBits raw+cap) := by
  obtain ⟨B,work⟩:=CellsRows.polynomial
  let T : FaceCost.P:=.comp CounterTable.entries.cap (.plus .var (.k 1))
  let J : FaceCost.P:=.comp joint.cap B
  let H : FaceCost.P:=.plus (.plus T B) (.plus (.times (.k 3) J) (.k 4))
  refine ⟨H,fun raw cap hd hs hp=>?_⟩
  let N:=inputBits raw+cap
  let rows:=CellsRows.batch raw cap (table cap)
  have bw : width rows.val+rows.cost≤B.atN N := work raw cap hd hs hp
  have tb : CounterTable.entries.cost cap≤T.atN N :=
    ((Nat.le_add_left _ _).trans (CounterTable.entries.valid cap)).trans
      (CounterTable.entries.cap.monotone (show cap+1≤N+1 by dsimp [N];omega))
  have jj := (joint.valid rows.val).trans (joint.cap.monotone (show width rows.val≤B.atN N by omega))
  have eq : joint.val rows.val=(((Separate.radius (p raw cap) (c raw cap):ℚ),(P raw cap,S raw cap)),sites raw cap) := by
    dsimp only [rows];rw [CellsRows.batch_exact];exact joint_value _ _
  have cover:=covers rows.val
  rw [eq] at cover
  change CompletionTheorem.bitTime (P raw cap) (S raw cap)≤joint.cost rows.val at cover
  change width (joint.val (CellsRows.batch raw cap (CounterTable.entries.val cap)).val)+
    (CounterTable.entries.cost cap+(CellsRows.batch raw cap (CounterTable.entries.val cap)).cost+
     joint.cost (CellsRows.batch raw cap (CounterTable.entries.val cap)).val+
     width (joint.val (CellsRows.batch raw cap (CounterTable.entries.val cap)).val)+4)+
    CompletionTheorem.bitTime _ _≤T.atN N+B.atN N+(3*joint.cap.atN (B.atN N)+4)
  rw [CounterTable.entries_value]
  change width (joint.val rows.val)+(CounterTable.entries.cost cap+rows.cost+joint.cost rows.val+
    width (joint.val rows.val)+4)+CompletionTheorem.bitTime _ _≤_
  omega

end MostLikelyDelaunay.Cells
