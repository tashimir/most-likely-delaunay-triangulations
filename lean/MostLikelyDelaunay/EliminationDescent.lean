-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationPivot
import MostLikelyDelaunay.EliminationColumn
import MostLikelyDelaunay.CompileFirst

namespace MostLikelyDelaunay.EliminationDescent
open WordMachine PlaneEmbeddingXor EliminationRows
open CompilePair (pairWord)
open CompileFirst (binary run_binary)
open TMRegisterScan (record bank)
open EliminationPivot (matrix)

def wireState (n : ℕ) (rs : List (Row n)) (history : List Word) : Word :=
  pairWord (List.replicate n true) (pairWord (matrix n rs) (bank history))

private def side (b : Bool) := GraphScan.machine (CompilePair.project b)
private abbrev thenDo := Compose.machine
private def predPass : GraphScan.Pass 1 where
  move q b := (1,if q=0 then none else some b)
  finish _ := none

private theorem pred_copy (x : Word) : GraphScan.scan predPass 1 x=x := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (a::·) ih

private def dim := thenDo (side true) (GraphScan.machine predPass)
private def dataRows := thenDo (side false) (side true)
private def history := thenDo (side false) (side false)
private def newPivot := binary dataRows dim EliminationPivot.machine
private def newRows := binary dataRows newPivot EliminationColumn.machine
private def newHist := binary newPivot history CompilePair.join

def machine := binary dim (binary newRows newHist CompilePair.join) CompilePair.join

def stepWord (x : Word) : Word := (execute machine x []).val

theorem step_exact (n : ℕ) (rs : List (Row (n+1))) (h : List Word) :
    stepWord (wireState (n+1) rs h)=wireState n (rs.map (clear n (pivot n rs))) (wire n (pivot n rs)::h) := by
  let x:=wireState (n+1) rs h
  have unpack (b : Bool) (u v : Word) :
      (execute (side b) (pairWord u v) []).val=if b then u else v := CompilePair.project_ok b u v
  have hd : (execute dim x []).val=List.replicate n true := by
    dsimp only [x]
    rw [dim,Compose.exact_result,wireState,unpack,ite_eq_left rfl,GraphScan.execute_scan]
    exact pred_copy (List.replicate n true)
  have hm : (execute dataRows x []).val=matrix (n+1) rs := by
    dsimp only [x]
    rw [dataRows,Compose.exact_result,wireState,unpack,ite_eq_right (by decide),unpack,ite_eq_left rfl]
  have hh : (execute history x []).val=bank h := by
    dsimp only [x]
    rw [history,Compose.exact_result,wireState,unpack,ite_eq_right (by decide),unpack,ite_eq_right (by decide)]
  have hp : (execute newPivot x []).val=wire n (pivot n rs) := by
    rw [newPivot,run_binary,hm,hd,EliminationPivot.exact_pivot]
  have hr : (execute newRows x []).val=matrix n (rs.map (clear n (pivot n rs))) := by
    rw [newRows,run_binary,hm,hp]
    exact EliminationColumn.exact_column n (pivot n rs) rs
  have hs : (execute newHist x []).val=bank (wire n (pivot n rs)::h) := by
    rw [newHist,run_binary,hp,hh,CompilePair.join_ok]
    rfl
  change (execute machine x []).val=_
  rw [machine,run_binary,run_binary,hd,hr,hs,CompilePair.join_ok,CompilePair.join_ok,wireState]

theorem matrix_length (n : ℕ) (rs : List (Row n)) :
    (matrix n rs).length=rs.length*(2*(n+1)+1) := by
  induction rs with
  | nil=>simp [matrix,bank]
  | cons r rs ih=>
    change (record (wire n r)++matrix n rs).length=_
    rw [List.length_append,Bootstrap.record_size,wire_length,ih,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem length_state (n : ℕ) (rs : List (Row n)) (h : List Word) :
    (wireState n rs h).length=2*n+2*(rs.length*(2*(n+1)+1))+(bank h).length+2 := by
  simp only [wireState,pairWord,List.length_append,Bootstrap.record_size,
    List.length_replicate,matrix_length]
  omega

theorem step_growth (n : ℕ) (rs : List (Row (n+1))) (h : List Word) :
    (stepWord (wireState (n+1) rs h)).length ≤ (wireState (n+1) rs h).length+(2*n+3) := by
  rw [step_exact,length_state,length_state,List.length_map]
  have push (p : Word) : (bank (p::h)).length=2*p.length+1+(bank h).length := by
    change (record p++bank h).length=_
    rw [List.length_append,Bootstrap.record_size]
  rw [push,wire_length]
  nlinarith only [Nat.zero_le rs.length]

theorem after_steps (k n : ℕ) (rs : List (Row (n+k))) (h : List Word) :
    ∃ (rs' : List (Row n)) (h' : List Word),
      stepWord^[k] (wireState (n+k) rs h)=wireState n rs' h' ∧
      (wireState n rs' h').length ≤ (wireState (n+k) rs h).length+k*(2*(n+k)+3) := by
  induction k generalizing h with
  | zero=>exact ⟨rs,h,rfl,by simp⟩
  | succ k ih=>
    let m:=n+k
    let rs1:=rs.map (clear m (pivot m rs))
    let h1:=wire m (pivot m rs)::h
    obtain ⟨rr,hh,transit,size⟩:=ih rs1 h1
    have a:=step_growth m rs h
    rw [step_exact] at a
    refine ⟨rr,hh,?_,?_⟩
    · rw [Function.iterate_succ_apply]
      change stepWord^[k] (stepWord (wireState (m+1) rs h))=_
      rw [step_exact]
      exact transit
    · change (wireState m rs1 h1).length≤(wireState (m+1) rs h).length+(2*m+3) at a
      change (wireState n rr hh).length≤(wireState m rs1 h1).length+k*(2*m+3) at size
      change _≤(wireState (m+1) rs h).length+(k+1)*(2*(m+1)+3)
      nlinarith only [a,size,Nat.zero_le k]

def width : FaceCost.P := .plus .var (.times .var (.plus (.times (.k 2) .var) (.k 3)))

theorem iterated_width (n : ℕ) (rs : List (Row n)) (h : List Word) (k : ℕ) (hk : k≤n) :
    (stepWord^[k] (wireState n rs h)).length≤width.atN ((wireState n rs h).length+n) := by
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hk
  have dim_eq : n=m+k:=by omega
  clear hm
  subst n
  obtain ⟨rr,hh,terminal,le⟩:=after_steps k m rs h
  rw [terminal]
  apply le.trans
  let z:=(wireState (m+k) rs h).length
  change z+k*(2*(m+k)+3)≤(z+(m+k))+(z+(m+k))*(2*(z+(m+k))+3)
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

def pivots : (n : ℕ) → List (Row n) → List Word → List Word
  | 0,_,h=>h
  | n+1,rs,h=>let p:=pivot n rs; pivots n (rs.map (clear n p)) (wire n p::h)

theorem terminal (n : ℕ) (rs : List (Row n)) (h : List Word) :
    ∃ rr : List (Row 0), stepWord^[n] (wireState n rs h)=wireState 0 rr (pivots n rs h) := by
  induction n generalizing h with
  | zero=>exact ⟨rs,rfl⟩
  | succ n ih=>
    rw [Function.iterate_succ_apply,step_exact]
    exact ih _ _

end MostLikelyDelaunay.EliminationDescent
