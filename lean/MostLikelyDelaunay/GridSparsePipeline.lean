-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridSparseTableBits

set_option maxHeartbeats 400000
namespace MostLikelyDelaunay.GridSparsePipeline
open GridEdgeListProducer GridSparseLabels GridSparseLabelBits GridSparseTableBits BitArithmeticWords
open GridCurves PlaneEmbeddingForest PlaneLayoutGrid FaceCost BitGridInputEmbedding GridDiskPacked

abbrev Drawer := (n : ℕ) → List (Port n) → Meter (Option (List Coord))

def validate (n : ℕ) : List Arc → Meter (Option (List (Port n)))
  | [] => ⟨some [],1⟩
  | e::es =>
    if h : e.1<n ∧ e.2<n then
      let r := validate n es
      ⟨r.val.map (⟨⟨e.1,h.1⟩,⟨e.2,h.2⟩⟩ :: ·),r.cost+8*(n+e.1+e.2+1)⟩
    else ⟨none,8*(n+e.1+e.2+1)⟩

theorem validate_rows (es : List (Port n)) : (validate n (rawLabels es)).val=some es ∧
    (validate n (rawLabels es)).cost≤es.length*(24*(n+1))+1 := by
  induction es with
  | nil => simp [validate,rawLabels]
  | cons e es ih =>
    have h := And.intro e.1.isLt e.2.isLt
    change (validate n ((e.1.val,e.2.val)::rawLabels es)).val=some (e::es) ∧ _
    refine ⟨?_,?_⟩
    · rw [validate,dite_eq_left h]
      change (validate n (rawLabels es)).val.map (e :: ·)=some (e::es)
      rw [ih.1]; rfl
    change (validate n ((e.1.val,e.2.val)::rawLabels es)).cost≤(es.length+1)*(24*(n+1))+1
    rw [validate,dite_eq_left h,Nat.add_mul,one_mul]
    change (validate n (rawLabels es)).cost+8*(n+e.1.val+e.2.val+1)≤es.length*(24*(n+1))+(24*(n+1))+1
    omega

structure Result where
  table : List (ℕ × Coord)
  layout : PlaneLayoutGridTables.Input
  sites : List Point
  cells : List Point
  completion : List Point

def finish (ds : List ℕ) (ps es : List Coord) (t u : ℚ) : Meter (Option Result) :=
  let x := data ps es
  let rows := restore ds ps
  let check := GridDrawingCheckBits.program
  if check.val x.val then
    let r := PlaneLayoutFromGrid.run ds.length es.length x.val t u
    let ans := CompletionTheorem.output r.val.1 r.val.2
    ⟨some ⟨rows.val,x.val,r.val.1,r.val.2,ans⟩,
      x.cost+rows.cost+check.cost x.val+(r.cost+CompletionTheorem.bitTime r.val.1 r.val.2)+2⟩
  else ⟨none,x.cost+check.cost x.val+2⟩

def inputSize (raw : List Arc) (t u : ℚ) := inputBits raw+width t+width u+10

def dispatch (draw : Drawer) (ds : List ℕ) (ns : List Arc) (c : ℕ) (t u : ℚ) : Meter (Option Result) :=
  let b := validate ds.length ns
  let startCost := c+b.cost+10*(ds.length+ns.length+1)^2
  match b.val with
  | none => ⟨none,startCost⟩
  | some es =>
    let g := draw ds.length es
    match g.val with
    | none => ⟨none,startCost+g.cost+2⟩
    | some ps =>
      let r := finish ds ps ns t u
      ⟨r.val,startCost+g.cost+r.cost+4⟩

def run (draw : Drawer) (raw : List Arc) (t u : ℚ) : Meter (Option Result) :=
  let d := compress raw
  dispatch draw d.val.1 d.val.2 d.cost t u

theorem input_fits (raw : List Arc) :
    raw.length≤ inputBits raw ∧ (names raw).length≤2*inputBits raw ∧ (encoded raw).length=raw.length := by
  have input (rs : List Arc) : rs.length ≤ inputBits rs := by
    induction rs with
    | nil => simp
    | cons p ps ih =>
      change ps.length+1≤(p.1.bits.length+1+(p.2.bits.length+1+volume (fields ps)))+1
      change ps.length≤volume (fields ps)+1 at ih; omega
  exact ⟨input raw,(compact raw).2.trans (Nat.mul_le_mul_left 2 (input raw)),by simp [encoded]⟩

attribute [local irreducible] DrawingToCells.CompletionInput CompletionTheorem.Specification PlaneLayoutFromGrid.run

theorem finish_spec : ∃ C k : ℕ, ∀ raw : List Arc, ∀ (out : Output (encoded raw)),
    compute (encoded raw)=some out → RoutingInput.Cubic (encoded raw).get →
    ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    let ps := List.ofFn (fun i => (out.grid.x i,out.grid.y i))
    let f := finish (names raw) ps (rawLabels (encoded raw)) t u
    ∃ r, f.val=some r ∧
      r.table=List.ofFn (fun i => ((names raw).get i,out.grid.x i,out.grid.y i)) ∧
      r.layout=PlaneLayoutGridTables.input out.grid ∧
      DrawingToCells.CompletionInput r.sites r.cells ∧ CompletionTheorem.Specification r.sites r.cells ∧
      r.completion=CompletionTheorem.output r.sites r.cells ∧ r.cells.length≤96643*((names raw).length+1)^3 ∧
      f.cost≤C*(inputSize raw t u+1)^k := by
  obtain ⟨C,k,checkCost⟩ := GridDrawingCheckBits.polynomial
  obtain ⟨D,j,stage⟩ := PlaneLayoutFromGrid.construct
  let q : FaceCost.P := .times (.k 320) (.times (.plus .var (.k 1)) (.plus .var (.k 1)))
  let p : FaceCost.P := .plus (.times (.k 12) q) (.plus (.times (.k C) (powP q k)) (.times (.k D) (powP q j)))
  obtain ⟨F,l,cap⟩ := p.power
  refine ⟨F,l,fun raw out done cubic {t u} ht hu => ?_⟩
  let ps := List.ofFn (fun i => (out.grid.x i,out.grid.y i))
  let es := rawLabels (encoded raw)
  let x := PlaneLayoutGridTables.input out.grid
  let r := PlaneLayoutFromGrid.run (names raw).length (encoded raw).length x t u
  let N := inputSize raw t u
  have dataOK : (data ps es).val=x := data_exact out
  have check := (GridDrawingCheckBits.recognizes out.grid).2 out.planar
  change GridDrawingCheckBits.program.val x=true at check
  have elen : es.length=(encoded raw).length := by simp [es,rawLabels]
  have eval : (finish (names raw) ps es t u).val=some
      ⟨(restore (names raw) ps).val,x,r.val.1,r.val.2,CompletionTheorem.output r.val.1 r.val.2⟩ := by
    simp only [finish,dataOK,check,ite_true,elen,r]
  have time : (finish (names raw) ps es t u).cost=(data ps es).cost+
      (restore (names raw) ps).cost+GridDrawingCheckBits.program.cost x+
      (r.cost+CompletionTheorem.bitTime r.val.1 r.val.2)+2 := by
    simp only [finish,dataOK,check,ite_true,elen,r]
  obtain ⟨ready,spec,count,cells⟩ := stage out.grid out.planar (out.labels ▸ cubic) ht hu
  let ans : Result := ⟨(restore (names raw) ps).val,x,r.val.1,r.val.2,CompletionTheorem.output r.val.1 r.val.2⟩
  refine ⟨ans,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact eval
  · exact restore_names raw out
  · rfl
  · change DrawingToCells.CompletionInput r.val.1 r.val.2
    exact ready
  · change CompletionTheorem.Specification r.val.1 r.val.2
    exact spec
  · rfl
  · exact count
  change (finish (names raw) ps es t u).cost≤F*(N+1)^l
  have a := data_time ps es
  rw [dataOK] at a
  have b := restore_time (names raw) ps 0
  have vb := names_volume raw
  have left : width (records 0 ps).val≤width x := by
    rw [←dataOK]
    change _≤width (records 0 ps).val+width (records 0 es).val+1
    omega
  obtain ⟨m,_,eq⟩ := input_fits raw
  have tab := table_width _ out done cubic
  change width x≤300*((encoded raw).length+1)^2+3 at tab
  have clen : (encoded raw).length+1≤N+1 := by dsimp only [N,inputSize]; omega
  have h := tab.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left clen 2)) 3)
  have ne : N+1≤(N+1)*(N+1) := Nat.le_mul_of_pos_right _ (by omega)
  have limit : PlaneLayoutFromGrid.size x t u+1 ≤ q.atN N := by
    change width x+width t+width u+4+1 ≤ 320*((N+1)*(N+1))
    rw [pow_two] at h
    dsimp only [N,inputSize] at ne ⊢
    dsimp only [N,inputSize] at h
    omega
  have small : width x+1≤q.atN N := (by unfold PlaneLayoutFromGrid.size at limit; omega)
  have spin := (checkCost x).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left small k))
  have enter := cells.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left limit j))
  apply le_trans _ (cap N)
  rw [time]
  simp only [p,P.atN,powP_at]
  change (data ps es).cost+(restore (names raw) ps).cost+GridDrawingCheckBits.program.cost x+
      (r.cost+CompletionTheorem.bitTime r.val.1 r.val.2)+2≤12*q.atN N+(C*(q.atN N)^k+D*(q.atN N)^j)
  have rawBound : inputBits raw+2≤q.atN N := by
    change inputBits raw+2≤320*((N+1)*(N+1))
    have hN : inputBits raw+2≤N+1 := by dsimp [N,inputSize]; omega
    omega
  change r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤D*(q.atN N)^j at enter
  omega

end MostLikelyDelaunay.GridSparsePipeline
