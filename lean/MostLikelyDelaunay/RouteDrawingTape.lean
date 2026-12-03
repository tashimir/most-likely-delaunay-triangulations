-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.DrawingToCells
import MostLikelyDelaunay.CompletionDecoding

namespace MostLikelyDelaunay.RouteDrawingTape

open GridCurves FaceCost CompletionBudget OrthogonalVisibility

abbrev Rows := List Point

def limits {n m} (D : Bars n m) : Rows := List.ofFn (fun v => (D.left v,D.right v))
def heights {n m} (D : Bars n m) : Rows := List.ofFn (fun v => ((v.val:ℚ),D.level v))
def columns {n m} (D : Bars n m) : Rows := List.ofFn (fun e => ((e.val:ℚ),D.column e))
def incidence {n m} (D : Bars n m) : Rows := List.ofFn (fun e => (((D.low e).val:ℚ),((D.high e).val:ℚ)))

def tables {n m} (D : Bars n m) (t u : ℚ) : List Rows :=
  [limits D,heights D,columns D,incidence D,[(t,u)]]

def pack (groups : List Rows) := groups.flatMap tape

def read (fuel : ℕ) : ℕ → List Bool → Option (List (List CompletionDecoding.RawPoint) × List Bool)
  | 0,bs => some ([],bs)
  | k+1,bs => do
      let (head,tail) ← CompletionDecoding.points fuel bs
      let (groups,rest) ← read fuel k tail
      return (head::groups,rest)

theorem read_tables (k : ℕ) (groups : List Rows) (s : List Bool) (fuel : ∀ g∈groups,g.length<k) :
    read k groups.length (pack groups++s)=some (groups.map (List.map CompletionDecoding.raw),s) := by
  induction groups with
  | nil => simp [pack,read]
  | cons g gs ih =>
    have ht := ih (fun x hx => fuel x (.tail _ hx))
    have hh := CompletionDecoding.points_exact g (pack gs++s) k (fuel g (.head _))
    change (do
      let (a,b) ← CompletionDecoding.points k ((tape g++pack gs)++s)
      let (c,d) ← read k gs.length b
      return (a::c,d))=_
    rw [List.append_assoc,hh]
    change (read k gs.length (pack gs++s)).bind _=_
    rw [ht]; rfl

def input {n m} (D : Bars n m) (t u : ℚ) := pack (tables D t u)

theorem readable {n m} (D : Bars n m) (t u : ℚ) :
    read ((input D t u).length+1) 5 (input D t u)=some ((tables D t u).map (List.map CompletionDecoding.raw),[]) := by
  have contained (groups : List Rows) (g : Rows) (hg : g∈groups) : g.length≤(pack groups).length := by
    induction groups with
    | nil => cases hg
    | cons x xs ih =>
      change g.length≤(tape x++pack xs).length
      rw [List.length_append,tape_length]
      rcases List.mem_cons.mp hg with rfl|hx
      · exact (list_bound g).1.trans (Nat.le_add_right ..)
      · exact (ih hx).trans (Nat.le_add_left ..)
  have h := read_tables ((input D t u).length+1) (tables D t u) []
    (fun g hg => Nat.lt_succ_of_le (contained _ g hg))
  rw [List.append_nil] at h
  exact h

private theorem project_width (rows : Rows) :
    width (rows.map Prod.fst)+width (rows.map Prod.snd)=width rows+1 := by
  induction rows with
  | nil => decide
  | cons row rows ih =>
    change (width row.1+1+width (rows.map Prod.fst))+(width row.2+1+width (rows.map Prod.snd))=
      width row.1+width row.2+1+1+width rows+1
    omega

private theorem row_width (rows : Rows) : width rows ≤ 3*siteBits rows+3 := by
  have h := encoded_width rows []
  change width rows+1+1 ≤ 3*(siteBits rows+1)+1 at h; omega

theorem encoding_bound {n m} (D : Bars n m) (t u : ℚ) :
    DrawingToCells.encodingSize D t u+1 ≤ 8*((input D t u).length+1) := by
  let L := limits D
  let H := heights D
  let X := columns D
  let E := incidence D
  let P : Rows := [(t,u)]
  have sz : (input D t u).length = siteBits L+siteBits H+siteBits X+siteBits E+siteBits P := by
    simp [input,pack,tables,List.length_append,tape_length,L,H,X,E,P,Nat.add_assoc]
  have leftEq : List.ofFn D.left=L.map Prod.fst := by simp [L,limits,List.map_ofFn,Function.comp_def]
  have rightEq : List.ofFn D.right=L.map Prod.snd := by simp [L,limits,List.map_ofFn,Function.comp_def]
  change (((width (List.ofFn D.left)+width (List.ofFn D.right)+1)+(width H+width X+1)+1)+
      width E+width t+width u+n+m+1)+1 ≤ _
  rw [leftEq,rightEq,project_width,sz]
  have ln : n≤siteBits L := by simpa [L,limits] using (list_bound L).1
  have lm : m≤siteBits X := by simpa [X,columns] using (list_bound X).1
  have pw := row_width P
  change width t+width u+1+1+1≤3*siteBits P+3 at pw
  have := row_width L; have := row_width H; have := row_width X; have := row_width E
  have nonempty (r : Rows) : 0<siteBits r := by cases r <;> simp [siteBits]
  have := nonempty L; have := nonempty H; have := nonempty X; have := nonempty E; have := nonempty P
  omega

end MostLikelyDelaunay.RouteDrawingTape
