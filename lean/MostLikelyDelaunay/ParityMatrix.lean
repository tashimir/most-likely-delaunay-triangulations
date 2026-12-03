-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ParityEquation
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.EliminationSolver

namespace MostLikelyDelaunay.ParityMatrix
open WordMachine PlaneEmbeddingTree PlaneEmbeddingXor PlaneEmbeddingChords
open CompilePair (pairWord join join_ok)
open CompileLists (pack pack_append)
open Fold (thenDo call side halves invoke)
open EliminationRows (wire)
open ParityEquation (chord)
open FaceCost (P)

def book (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) := pack (chord t) cs

def acc (t : PlaneEmbeddingTree.Tree n) (suffix : List (Chord t)) := pairWord (book t suffix)
    (EliminationPivot.matrix n (PlaneEmbeddingChords.matrix t suffix))

private def oldChords := thenDo (side true) (side true)
private def oldRows := thenDo (side true) (side false)
private def pairInput := call (side false) oldChords join
private def generated := thenDo pairInput (MapEnv.machine ParityEquation.machine)
private def mergeRows := thenDo (call generated oldRows join)
  (GraphScan.machine (CompileLists.unpackPass true))
private def single := MapEnv.feed join (call pairInput mergeRows join)

private theorem packed_rows (rs : List (Row n)) : pack (wire n) rs=EliminationPivot.matrix n rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>exact congrArg (TMRegisterScan.record (wire n r)++·) ih

private theorem run_single (t : PlaneEmbeddingTree.Tree n) (suf : List (Chord t)) (e : Chord t) :
    (execute single (acc t suf) (chord t e)).val=acc t (e::suf) := by
  let v:=pairWord (acc t suf) (chord t e)
  have first : (execute (side true) v []).val=acc t suf:=halves true _ _
  have next : (execute (side false) v []).val=chord t e:=halves false _ _
  have oldcs : (execute oldChords v []).val=book t suf := by
    rw [oldChords,thenDo,Compose.exact_result,first];exact halves true _ _
  have oldrs : (execute oldRows v []).val=pack (wire n) (PlaneEmbeddingChords.matrix t suf) := by
    rw [oldRows,thenDo,Compose.exact_result,first,packed_rows];exact halves false _ _
  have key : (execute pairInput v []).val=pairWord (chord t e) (book t suf) := by
    rw [pairInput,invoke,next,oldcs,join_ok]
  have gen : (execute generated v []).val=pack (wire n) (suf.map (equation t e)) := by
    rw [generated,thenDo,Compose.exact_result,key]
    exact MapEnv.exact_map (chord t) (chord t) (wire n) (equation t) _
      (ParityEquation.equation_ok t) e suf
  have merged : (execute mergeRows v []).val=pack (wire n) (PlaneEmbeddingChords.matrix t (e::suf)) := by
    rw [mergeRows,thenDo,Compose.exact_result,invoke,gen,oldrs,join_ok,CompileLists.append_exact]
    exact (pack_append (wire n) _ _).symm
  rw [single,MapEnv.feed_ok,join_ok]
  change (execute (call pairInput mergeRows join) v []).val=_
  rw [invoke,key,merged,join_ok,packed_rows]
  rfl

private def width : P := .times (.k 16) (FaceCost.powP (.plus .var (.k 2)) 3)
private def prep := call (EmptyMachine.fixed (pairWord [] [])) FoldReverse.machine join
def machine := thenDo (thenDo prep (Fold.machine single width)) (side false)

private theorem add_chords (xs s : List α) : xs.foldl (fun prev x=>x::prev) s=xs.reverse++s := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem count_rows (t : PlaneEmbeddingTree.Tree n) (s : List (Chord t)) :
    (PlaneEmbeddingChords.matrix t s).length≤s.length^2 := by
  have e:=matrix_size t s
  have b:=Nat.mul_le_mul_left s.length (Nat.sub_le s.length 1)
  nlinarith

private theorem bound (t : PlaneEmbeddingTree.Tree n) (pre rest : List (Chord t)) :
    let w:=Fold.state (acc t) (chord t) [] (pre++rest)
    (Fold.state (acc t) (chord t) pre.reverse rest).length ≤ width.atN (w.length+(pre++rest).length) := by
  let z:=(Fold.state (acc t) (chord t) [] (pre++rest)).length+(pre++rest).length
  have start : z=3+(book t pre).length+(book t rest).length+pre.length+rest.length := by
    simp only [z,Fold.state,acc,pairWord,List.length_append,Bootstrap.record_size,
      book,pack_append]
    change 2*(2*0+1+0)+1+_+_=_
    omega
  have now : (Fold.state (acc t) (chord t) pre.reverse rest).length=
      4*(book t pre).length+2*((PlaneEmbeddingChords.matrix t pre.reverse).length*(2*(n+1)+1))+
      (book t rest).length+3 := by
    simp only [Fold.state,acc,pairWord,List.length_append,Bootstrap.record_size,
      EliminationDescent.matrix_length,book,FoldReverse.pack_reverse]
    omega
  have rowBound : (PlaneEmbeddingChords.matrix t pre.reverse).length*(2*(n+1)+1)
      ≤z^2*(2*(z+1)+1) := by
    cases pre with
    | nil=>simp [PlaneEmbeddingChords.matrix]
    | cons e es=>
      have len1:=(ParityPaths.path_width t e.1).1
      have L : (book t (e::es)).length=2*(2*(ParityPaths.path t e.1).length+1+
            (ParityPaths.path t e.2).length)+1+(book t es).length := by
        change (TMRegisterScan.record (chord t e)++book t es).length=_
        rw [List.length_append,Bootstrap.record_size,chord,pairWord,List.length_append,Bootstrap.record_size]
      have rowCount:=count_rows t (e::es).reverse
      rw [List.length_reverse] at rowCount
      exact Nat.mul_le_mul (rowCount.trans (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  change _≤16*(z+2)^3
  rw [now]
  nlinarith only [rowBound,start,Nat.zero_le (book t pre).length,Nat.zero_le (book t rest).length,
    Nat.zero_le pre.length,Nat.zero_le rest.length,Nat.zero_le (z^2),Nat.zero_le z]

theorem exact_matrix (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) :
    (execute machine (book t cs) []).val=EliminationPivot.matrix n (PlaneEmbeddingChords.matrix t cs) := by
  have init : (execute prep (book t cs) []).val=Fold.state (acc t) (chord t) [] cs.reverse := by
    rw [prep,invoke,EmptyMachine.fixed_ok]
    change (execute join (pairWord [] []) (execute FoldReverse.machine (pack (chord t) cs) []).val).val=_
    rw [FoldReverse.exact_reverse,join_ok];rfl
  have go:=Fold.exact_fold (acc t) (chord t) (fun s e=>e::s) single width (run_single t) [] cs.reverse
  rw [machine,thenDo,Compose.exact_result,Compose.exact_result,init,go]
  · rw [add_chords,List.append_nil,List.reverse_reverse];exact halves false _ _
  · rintro pre rest h
    rw [h,add_chords,List.append_nil];exact bound t pre rest

theorem exact_assemble (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) :
    (execute machine (book t cs) []).val=EliminationPivot.matrix n (PlaneEmbeddingMatrixBits.assemble t cs).val := by
  rw [exact_matrix,(PlaneEmbeddingMatrixBits.assembled t cs).1]

theorem book_width (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) :
    (book t cs).length≤cs.length*(6*((2*n+4)*PlaneEmbeddingTree.size t)+3) := by
  induction cs with
  | nil=>simp [book,pack]
  | cons e es ih=>
    change (TMRegisterScan.record (chord t e)++book t es).length≤_
    rw [List.length_append,Bootstrap.record_size,chord,pairWord,List.length_append,
      Bootstrap.record_size,List.length_cons]
    rw [Nat.add_mul es.length 1,one_mul]
    have a:=(ParityPaths.path_width t e.1).2
    have b:=(ParityPaths.path_width t e.2).2
    omega

def solvePaths := Compose.machine machine EliminationSolver.machine

theorem exact_flips (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) :
    (execute solvePaths (book t cs) (List.replicate n true)).val=
      wire n (solve n (PlaneEmbeddingChords.matrix t cs)).val := by
  rw [solvePaths,Compose.exact_result,exact_matrix,EliminationSolver.exact_solve]

theorem time : ∃ c d : ℕ,∀ (n : ℕ) (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)),
    (execute solvePaths (book t cs) (List.replicate n true)).cost ≤
      c*(cs.length*(6*((2*n+4)*PlaneEmbeddingTree.size t)+3)+n+1)^d := by
  obtain ⟨c,d,est⟩:=WordMachine.cost solvePaths
  refine ⟨c,d,fun n t cs=>?_⟩
  have h:=est (book t cs) (List.replicate n true)
  rw [List.length_replicate] at h
  have size:=book_width t cs
  exact (Nat.le_add_left ..).trans (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

end MostLikelyDelaunay.ParityMatrix
