-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.FrontBatch
import MostLikelyDelaunay.Renaming
import MostLikelyDelaunay.EndpointGeometry

namespace MostLikelyDelaunay.BoundedEdges
open WordMachine ClassesEncoding GridEdgeListProducer SingleSchedule IncidenceWriter DenseLabels

def readRanks (n : ℕ) : Word→List ℕ
  | []=>[]
  | true::w=>readRanks (n+1) w
  | false::w=>n::readRanks 0 w

private theorem field (n a : ℕ) (tail : Word) :
    readRanks a (List.replicate n true++false::tail)=(a+n)::readRanks 0 tail := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ,List.cons_append,readRanks,ih];congr 1;omega

theorem read_exact (ns : List ℕ) :
    readRanks 0 (FrontBatch.unaryBank ns)=ns := by
  induction ns with
  | nil=>rfl
  | cons n ns ih=>
    change readRanks 0 ((List.replicate n true++[false])++FrontBatch.unaryBank ns)=_
    rw [List.append_assoc,List.singleton_append,field,Nat.zero_add,ih]

def graph (w : Word) := ((pairs (readRanks 0 w)).val).getD []

theorem read_graph (es : List Arc) : graph (rankWord es)=es := by
  unfold graph
  rw [show rankWord es=FrontBatch.unaryBank (GridSparseLabelBits.fields es) by rfl,read_exact,pairs_fields]
  rfl

def bound (k : ℕ) := 2*k*(2*k+1)
private def tab (F : Constants) (d k : ℕ) := Catalogue.machine
  (Catalogue.generate (fun w=>Catalogue.target F d (graph w)) (bound k) [])

def machine (F : Constants) (d k : ℕ) := Compose.machine FrontBatch.compactEdges (tab F d k)

theorem coordinates (F : Constants) (d k : ℕ) (w : Word) (h : (decode w).val.1.length≤k) :
    (execute (machine F d k) w []).val=Catalogue.target F d (decode w).val.1 := by
  let es:=(decode w).val.1
  rw [machine,Compose.exact_result,FrontBatch.compact_arcs,tab,
    Catalogue.exact_table,Catalogue.evaluates,List.reverse_nil,List.nil_append]
  change Catalogue.target F d (graph ((rankWord (dense es)).take (bound k)))=_
  change es.length≤k at h
  have small : (rankWord (dense es)).length≤bound k := by
    apply (rank_length es).trans
    unfold bound
    apply Nat.mul_le_mul <;> omega
  rw [List.take_of_length_le small,read_graph,Renaming.dense_target]

theorem bit_polynomial (F : Constants) (d k : ℕ) :
    ∃ m : Machine,∃ C e : ℕ,∀ w : Word,(decode w).val.1.length≤k →
      (execute m w []).val=QueryWriter.coordList (RepeatedConstruction.prepare F d (decode w).val.1).val.1 ∧
      (execute m w []).val.length+(execute m w []).cost≤C*(w.length+1)^e := by
  obtain ⟨C,e,h⟩:=WordMachine.cost (machine F d k)
  exact ⟨machine F d k,C,e,fun w hs=>⟨coordinates F d k w hs,by simpa using h w []⟩⟩

def DenseBackend (F : Constants) (d : ℕ) (p : Machine) := ∀ raw : List Arc,
    SingleConstruction.Degree raw → SingleConstruction.Simple raw → SingleConstruction.Planar raw →
    (execute p (rankWord (dense raw)) []).val=Catalogue.target F d (dense raw)

theorem of_dense_backend {F d p} (h : DenseBackend F d p) :
    OracleAssembly.GeometryCode F d (Compose.machine FrontBatch.compactEdges p) := by
  intro w ok
  rw [Compose.exact_result,FrontBatch.compact_arcs]
  exact (h _ ok.1 ok.2.1 ok.2.2).trans (Renaming.dense_target F d _)

end MostLikelyDelaunay.BoundedEdges
