-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridSparseCompletion

namespace MostLikelyDelaunay.GridSparseTableBits
open GridEdgeListProducer GridSparseLabels GridSparseLabelBits BitArithmeticWords
open PlaneEmbeddingForest PlaneLayoutGrid PlaneLayoutGridTables FaceCost

def records (i : ℕ) : List Coord → Meter (List Entry)
  | [] => ⟨[],1⟩
  | p::ps =>
    let r := records (i+1) ps
    let a : Entry := (i,p.1,p.2)
    ⟨a::r.val,r.cost+4*width a+4⟩

theorem records_time (i : ℕ) (ps : List Coord) : (records i ps).cost≤4*width (records i ps).val := by
  induction ps generalizing i with
  | nil => change 1≤4*1; decide
  | cons p ps ih =>
    change (records (i+1) ps).cost+4*width ((i,p.1,p.2):Entry)+4 ≤
      4*(width ((i,p.1,p.2):Entry)+1+width (records (i+1) ps).val)
    have := ih (i+1)
    omega

theorem records_array (f : Fin n → Coord) (i : ℕ) :
    (records i (List.ofFn f)).val =
      List.ofFn (fun j : Fin n => ((((i+j.val:ℕ):ℚ),(f j).1,(f j).2):Entry)) := by
  induction n generalizing i with
  | zero => simp [records]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f:=fun j : Fin (n+1) => ((((i+j.val:ℕ):ℚ),(f j).1,(f j).2):Entry))]
    simp only [records,Fin.val_zero,Nat.add_zero,ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext j
    simp [Nat.add_comm,Nat.add_left_comm]

theorem positions_exact {es : List (Port n)} {out : Output es} (h : compute es=some out) :
    positions es=some (List.ofFn fun v => (out.grid.x v,out.grid.y v)) := by
  unfold compute at h
  cases e : positions es with
  | none => simp [e] at h
  | some ps =>
    rw [e] at h
    dsimp only [Bind.bind,Option.bind] at h
    split at h
    next len =>
      split at h
      next distinct =>
        split at h
        next loops =>
          split at h
          next ok =>
            cases Option.some.inj h
            apply congrArg some
            subst n
            exact (List.ofFn_get ps).symm
          next => contradiction
        next => contradiction
      next => contradiction
    next => contradiction

def data (ps es : List Coord) : Meter Input :=
  let x := records 0 ps
  let y := records 0 es
  ⟨(x.val,y.val),x.cost+y.cost+2⟩

theorem data_exact {es : List (Port n)} (out : Output es) :
    (data (List.ofFn fun v => (out.grid.x v,out.grid.y v)) (rawLabels es)).val = input out.grid := by
  have id : rawLabels es=List.ofFn (fun j => ((es.get j).1.val,(es.get j).2.val)) := by
    unfold rawLabels
    nth_rw 1 [←List.ofFn_get es]
    simp only [List.map_ofFn,Function.comp_def]
  rw [id]
  simp only [data,records_array,Nat.zero_add,input]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [edge,out.labels]

theorem data_time (ps es : List Coord) : (data ps es).cost≤4*width (data ps es).val := by
  have x := records_time 0 ps
  have y := records_time 0 es
  change (records 0 ps).cost+(records 0 es).cost+2≤4*(width (records 0 ps).val+width (records 0 es).val+1)
  omega

def restore : List ℕ → List Coord → Meter (List (ℕ×Coord))
  | a::as,p::ps =>
    let next := restore as ps
    ⟨(a,p)::next.val,next.cost+a.bits.length+width (p.1:ℚ)+width (p.2:ℚ)+6⟩
  | _,_ => ⟨[],1⟩

theorem restore_val (xs : List ℕ) (ps : List Coord) : (restore xs ps).val=xs.zip ps := by
  induction xs generalizing ps with
  | nil => cases ps <;> rfl
  | cons x xs ih => cases ps <;> simp [restore,ih]

theorem restore_time (xs : List ℕ) (ps : List Coord) (i : ℕ) :
    (restore xs ps).cost≤volume xs+6*width (records i ps).val := by
  induction xs generalizing ps i with
  | nil =>
    cases ps with
    | nil => change 1≤0+6*1; decide
    | cons p ps => change 1≤0+6*(_+1+_ : ℕ); omega
  | cons x xs ih =>
    cases ps with
    | nil =>
      change 1≤x.bits.length+1+volume xs+6*1
      omega
    | cons p ps =>
      have t := ih ps (i+1)
      change (restore xs ps).cost+x.bits.length+width (p.1:ℚ)+width (p.2:ℚ)+6≤
        x.bits.length+1+volume xs+6*((width (i:ℚ)+(width (p.1:ℚ)+width (p.2:ℚ)+1)+1)+1+width (records (i+1) ps).val)
      omega

theorem restore_names (raw : List Arc) (out : Output (encoded raw)) :
    (restore (names raw) (List.ofFn fun i => (out.grid.x i,out.grid.y i))).val =
      List.ofFn (fun i => ((names raw).get i,out.grid.x i,out.grid.y i)) := by
  rw [restore_val]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem names_volume (raw : List Arc) : volume (names raw)≤ inputBits raw := by
  have c := List.dedup_sublist (l:=fields raw)
  have h := (c.map (fun x : ℕ => x.bits.length+1)).sum_le_sum
  exact (h (fun a _ => Nat.zero_le a)).trans (Nat.le_succ _)

end MostLikelyDelaunay.GridSparseTableBits
