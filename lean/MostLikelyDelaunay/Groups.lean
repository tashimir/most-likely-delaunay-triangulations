-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.FaceWire

namespace MostLikelyDelaunay.Groups
open BinaryOps (N)
open LayoutCode LayoutLists
open GraphScan (Pass scan)
open CompileUnary (tally)

private def byTwo : Pass 1 := ⟨fun q _=>if q=0 then (1,none) else (0,some true),fun _=>none⟩
private def byThree : Pass 2 := ⟨fun q _=>if q=0 then (1,none) else if q=1 then (2,none) else (0,some true),fun _=>none⟩

private def half : ℕ → ℕ | n+2=>half n+1 | _=>0
private def third : ℕ → ℕ | n+3=>third n+1 | _=>0

private theorem scan2 (n : ℕ) : scan byTwo 0 (tally n)=tally (half n) := by
  induction n using half.induct with
  | case1 n ih=>exact congrArg (true::·) ih
  | case2 n h=>cases n with
    | zero=>rfl
    | succ n=>cases n with
      | zero=>rfl
      | succ n=>exact (h n rfl).elim

private theorem scan3 (n : ℕ) : scan byThree 0 (tally n)=tally (third n) := by
  induction n using third.induct with
  | case1 n ih=>exact congrArg (true::·) ih
  | case2 n h=>cases n with
    | zero=>rfl
    | succ n=>cases n with
      | zero=>rfl
      | succ n=>cases n with
        | zero=>rfl
        | succ n=>exact (h n rfl).elim

private def halves : Op ℕ ℕ := ⟨half,GraphScan.machine byTwo,fun n=>(GraphScan.execute_scan ..).trans (scan2 n)⟩
private def thirds : Op ℕ ℕ := ⟨third,GraphScan.machine byThree,fun n=>(GraphScan.execute_scan ..).trans (scan3 n)⟩
private abbrev Args := List N × ℕ
private def atIndex (i : Op Args ℕ) : Op Args N := (i.pair fst).comp (nthD ⟨0⟩)
private def two : Op Args ℕ := snd.add snd
private def three : Op Args ℕ := two.add snd
private def edge := (atIndex two).pair (atIndex (two.add (konst 1)))
private def face := (atIndex three).pair ((atIndex (three.add (konst 1))).pair (atIndex (three.add (konst 2))))

def edges : Op (List N) (List (N×N)) :=
  (var.pair ((length.comp halves).comp LayoutFrameTools.range)).comp edge.mapE
def faces : Op (List N) (List (N×N×N)) :=
  (var.pair ((length.comp thirds).comp LayoutFrameTools.range)).comp face.mapE

abbrev ebin (p : ℕ×ℕ) := (N.mk p.1,N.mk p.2)
abbrev fbin (p : ℕ×ℕ×ℕ) := (N.mk p.1,N.mk p.2.1,N.mk p.2.2)

private theorem edgeCount (es : List (ℕ×ℕ)) : half ((GridSparseLabelBits.fields es).map N.mk).length=es.length := by
  induction es with
  | nil=>rfl
  | cons e es ih=>exact congrArg Nat.succ ih

private theorem faceCount (fs : List (ℕ×ℕ×ℕ)) : third ((FaceWire.fields fs).map N.mk).length=fs.length := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>exact congrArg Nat.succ ih

private theorem pair_shift (a b : N) (xs : List N) (i : ℕ) :
    edge.val (a::b::xs,i+1)=edge.val (xs,i) := by
  simp only [edge,atIndex,two,Op.pair,Op.comp,Op.add,snd,fst,konst,nthD,LayoutIndex.drop,LayoutIndex.hd]
  simp only [show i+1+(i+1)=i+i+2 by omega,show i+i+2+1=(i+i+1)+2 by omega,List.drop_succ_cons]

private theorem triple_shift (a b c : N) (xs : List N) (i : ℕ) :
    face.val (a::b::c::xs,i+1)=face.val (xs,i) := by
  simp only [face,atIndex,three,two,Op.pair,Op.comp,Op.add,snd,fst,konst,nthD,LayoutIndex.drop,LayoutIndex.hd]
  simp only [show i+1+(i+1)+(i+1)=i+i+i+3 by omega,
    show i+i+i+3+1=(i+i+i+1)+3 by omega,show i+i+i+3+2=(i+i+i+2)+3 by omega,List.drop_succ_cons]

theorem edges_value (es : List (ℕ×ℕ)) :
    edges.val ((GridSparseLabelBits.fields es).map N.mk)=es.map ebin := by
  change (List.range (half ((GridSparseLabelBits.fields es).map N.mk).length)).map (fun i=>edge.val ((GridSparseLabelBits.fields es).map N.mk,i))=_
  rw [edgeCount]
  induction es with
  | nil=>rfl
  | cons e es ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons]
    congr 1
    exact (List.map_congr_left (fun i _=>pair_shift ..)).trans ih

theorem faces_value (fs : List (ℕ×ℕ×ℕ)) :
    faces.val ((FaceWire.fields fs).map N.mk)=fs.map fbin := by
  change (List.range (third ((FaceWire.fields fs).map N.mk).length)).map (fun i=>face.val ((FaceWire.fields fs).map N.mk,i))=_
  rw [faceCount]
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons]
    congr 1
    exact (List.map_congr_left (fun i _=>triple_shift ..)).trans ih

end MostLikelyDelaunay.Groups
