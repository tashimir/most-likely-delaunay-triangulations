-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.BinaryMul
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.PackedMax
import MostLikelyDelaunay.PlaneLayoutGrid

namespace MostLikelyDelaunay.CellRows
open WordMachine LayoutCode LayoutLists LayoutIndex
open LayoutFrameTools BinaryOps PlaneLayoutGrid

abbrev Pos := N×N
abbrev Edge := ℕ×ℕ
abbrev Track := Pos×Pos
abbrev Data := List Pos×List Edge
abbrev Oriented := Edge×Track

def points (P : GridInput n m) : List Pos := List.ofFn fun i=>(⟨P.x i⟩,⟨P.y i⟩)
def edges (P : GridInput n m) : List Edge := List.ofFn fun e=>((P.g e).1.val,(P.g e).2.val)
def tape (P : GridInput n m) := enc (points P,edges P)

theorem coordinate_tape (P : GridInput n m) : enc (points P)=
    CompileLists.pack PackedBase.coord (List.ofFn fun i=>(P.x i,P.y i)) := by
  simp only [points,Rep.enc,CompileLists.pack,List.ofFn_eq_map,List.flatMap_map]
  rfl

private def decorated := OpMap ((konst (0:ℕ)).pair (@var Pos _))
private def asTable (ps : List (ℕ×Pos)) : GridComponentSeparation.Table :=
  ps.map fun (i,p)=>(i,p.1.n,p.2.n)

private def maximum : Op (List (ℕ×Pos)) N where
  val ps:=⟨PackedBase.mx (asTable ps)⟩
  tm:=PackedMax.machine
  run ps:=by
    have repr : enc ps=PackedBase.table (asTable ps) := by
      induction ps with
      | nil=>rfl
      | cons a l ih=>
        change CompilePair.pairWord (enc a) (enc l) = CompilePair.pairWord _ (PackedBase.table (asTable l))
        rw [ih];rfl
    rw [repr]
    exact PackedMax.exact_max _

def strideOp : Op (List Pos) N := ((konst (⟨1⟩:N)).pair (decorated.comp maximum)).comp plus

private theorem max_eq_sup (P : GridInput n m) :
    ((List.ofFn P.x).max?).getD 0=Finset.univ.sup P.x := by
  by_cases he : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v,_,hv⟩:=Finset.exists_mem_eq_sup Finset.univ he P.x
    have mv:(List.ofFn P.x).max?=some (P.x v):=by
      refine List.max?_eq_some_iff.mpr ⟨List.mem_ofFn.mpr ⟨v,rfl⟩,?_⟩
      intro a h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
      exact (Finset.le_sup (f:=P.x) (Finset.mem_univ i)).trans hv.le
    rw [mv,hv];rfl
  · have emp:(Finset.univ : Finset (Fin n))=∅:=Finset.not_nonempty_iff_eq_empty.mp he
    have empty:(List.ofFn P.x)=[]:=List.eq_nil_iff_forall_not_mem.mpr (by
      intro a h;obtain ⟨i,_⟩:=List.mem_ofFn.mp h;exact he ⟨i,Finset.mem_univ _⟩)
    simp [empty,emp]

theorem stride_ok (P : GridInput n m) : strideOp.val (points P)=⟨stride P⟩ := by
  change N.mk (1+PackedBase.mx (asTable ((points P).map (fun x=>(0,x)))))=_
  simp only [PackedBase.mx,asTable,points,List.map_ofFn,Function.comp_def]
  rw [max_eq_sup];rfl

def get (d : α) [Rep α] : Op (ℕ×List α) α := drop.comp (hd d)
theorem atIndex (f : Fin n→α) [Rep α] (i : Fin n) (d : α) :
    (get d).val (i.val,List.ofFn f)=f i := by
  change ((List.ofFn f).drop i.val).headD d=f i
  simp [List.headD_eq_head?_getD,List.head?_drop]

def vertex (P : GridInput n m) (i : Fin n) : Pos := (⟨row P i⟩,⟨P.x i⟩)
def oriented (P : GridInput n m) (e : Fin m) : Oriented :=
  (((lower P e).val,(upper P e).val),vertex P (lower P e),vertex P (upper P e))

variable (mul : Op (N×N) N)

def heights : Op (List Pos) (List Pos) :=
  let y:=(fst.pair snd.R).comp mul
  (strideOp.pair var).comp ((((y.pair snd.L).comp plus).pair snd.L).mapE)

theorem heights_ok (P : GridInput n m) (hm : ∀ a b,(mul.val (⟨a⟩,⟨b⟩)).n=a*b) :
    (heights mul).val (points P)=List.ofFn (vertex P) := by
  change (points P).map (fun p=>(N.mk ((mul.val (strideOp.val (points P),p.2)).n+p.1.n),p.1))=_
  rw [stride_ok];simp only [points,List.map_ofFn,Function.comp_def,hm];rfl

private def one : Op (List Pos×Edge) Oriented :=
  let first:=(snd.L.pair fst).comp (get ((⟨0⟩,⟨0⟩):Pos))
  let second:=(snd.R.pair fst).comp (get ((⟨0⟩,⟨0⟩):Pos))
  let descending:=(second.L.pair first.L).comp leOp
  choose descending ((snd.R.pair snd.L).pair (second.pair first)) (snd.pair (first.pair second))

def prepare : Op Data (List Pos × List Oriented) :=
  let ps:=fst.comp (heights mul)
  ps.pair ((ps.pair snd).comp one.mapE)

theorem prepare_value (P : GridInput n m) (hm : ∀ a b,(mul.val (⟨a⟩,⟨b⟩)).n=a*b) :
    (prepare mul).val (points P,edges P)=(List.ofFn (vertex P),List.ofFn (oriented P)) := by
  change ((heights mul).val (points P),(edges P).map (fun e=>one.val ((heights mul).val (points P),e)))=_
  rw [heights_ok mul P hm]
  simp only [edges,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn;funext e
  let a:=(P.g e).1
  let b:=(P.g e).2
  let ps:=List.ofFn (vertex P)
  let d:Pos:=(⟨0⟩,⟨0⟩)
  change (if decide (((get d).val (b.val,ps)).1.n≤((get d).val (a.val,ps)).1.n)
    then ((b.val,a.val),(get d).val (b.val,ps),(get d).val (a.val,ps))
    else ((a.val,b.val),(get d).val (a.val,ps),(get d).val (b.val,ps)))=_
  rw [atIndex (vertex P) a,atIndex (vertex P) b]
  by_cases lt : row P a<row P b
  · simp [vertex,oriented,lower,upper,a,b,lt,not_le_of_gt lt] at *
  · simp [vertex,oriented,lower,upper,a,b,lt,le_of_not_gt lt] at *

def machine := (prepare BinaryMul.product).tm

theorem exact_output (P : GridInput n m) :
    (execute machine (tape P) []).val = enc (List.ofFn (vertex P),List.ofFn (oriented P)) :=
  ((prepare BinaryMul.product).run _).trans (congrArg enc (prepare_value _ P (fun _ _=>rfl)))

end MostLikelyDelaunay.CellRows
