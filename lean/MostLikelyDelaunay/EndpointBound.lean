-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.BoundedEdges

namespace MostLikelyDelaunay.EndpointBound
open WordMachine ClassesEncoding GridEdgeListProducer GridSparseLabels GridSparseLabelBits
open IncidenceWriter DenseLabels SingleConstruction PlaneEmbeddingForest GridDiskPacked BitGridInputEmbedding

private def Conditions {n : ℕ} (xs : List (Port n)) : Prop :=
  (∀ i,(atVertex xs i).length=3) ∧ (darts xs).Nodup ∧ (∀ v∈roots xs,Spherical xs v)

private theorem conditions (es : List Arc) :
    (Degree es ∧ Simple es ∧ Planar es) ↔ Conditions (encoded es) := by
  constructor
  · intro h;exact ⟨input_degree es h.1,input_simple es h.2.1,h.2.2⟩
  · rintro ⟨deg,simple,planar⟩
    have injective : Function.Injective (GridSparseLabels.decode es) := by
      intro e f h
      apply Prod.ext
      · exact (compact es).1.get_inj_iff.mp (congrArg Prod.fst h)
      · exact (compact es).1.get_inj_iff.mp (congrArg Prod.snd h)
    refine ⟨?_,?_,planar⟩
    · intro v hv
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hv
      rw [←directed_names,←hi,List.filter_map,List.length_map]
      change ((darts (encoded es)).filter (fun a=>(names es).get a.1 == (names es).get i)).length=3
      have same (a : Port (names es).length) : ((names es).get a.1 == (names es).get i)=(a.1==i) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [beq_iff_eq] using (compact es).1.get_inj_iff
      simpa only [same,atVertex] using deg i
    · change (es++es.map Prod.swap).Nodup
      rw [←directed_names]
      exact simple.map injective

private theorem transfer {n m : ℕ} (h : n=m) (a : List (Port n)) (b : List (Port m)) (same : rawLabels a=rawLabels b) :
    Conditions a ↔ Conditions b := by
  subst m
  have inj : Function.Injective (fun p : Port n=>(p.1.val,p.2.val)) := by
    intro p q e;exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have eq:=List.map_injective_iff.mpr inj same
  rw [eq]

theorem dense_legal (es : List Arc) :
    (Degree (dense es) ∧ Simple (dense es) ∧ Planar (dense es)) ↔ (Degree es ∧ Simple es ∧ Planar es) := by
  rw [conditions,conditions]
  obtain ⟨n,e⟩:=idempotent es
  simp only [order,(compressed (dense es)).1,(compressed es).1] at n
  change (compress (dense es)).val.2=(compress es).val.2 at e
  rw [(compressed (dense es)).1,(compressed es).1] at e
  exact transfer n _ _ e

private theorem bit_digits (n : ℕ) : n.bits.length≤n := by
  induction n using Nat.binaryRec' with
  | zero=>decide
  | bit b n h ih=>
    rw [Nat.bits_append_bit n b h,List.length_cons]
    cases b <;> simp [Nat.bit] at h ⊢ <;> omega

private theorem binary_le_unary (ns : List ℕ) :
    (Words.encode ns).length≤2*(FrontBatch.unaryBank ns).length := by
  rw [←GraphSearch.bank_bits]
  induction ns with
  | nil=>decide
  | cons n ns ih=>
    change (TMRegisterScan.record n.bits++TMRegisterScan.bank (ns.map Nat.bits)).length≤
      2*((List.replicate n true++[false])++FrontBatch.unaryBank ns).length
    simp only [List.length_append,Bootstrap.record_size,List.length_replicate,List.length_nil,List.length_cons] at *
    have := bit_digits n
    omega

def representative (es : List Arc) := encode (dense es) 0

theorem representative_bits (es : List Arc) :
    (representative es).length≤4*es.length*(2*es.length+1)+1 := by
  have h:=binary_le_unary (fields (dense es))
  have k:=rank_length es
  change (FrontBatch.unaryBank (fields (dense es))).length≤_ at k
  change (false::Words.encode (fields (dense es))).length≤_
  simp only [List.length_cons]
  nlinarith only [h,k]

theorem representative_legal (es : List Arc) (h : Degree es ∧ Simple es ∧ Planar es) :
    Legal (representative es) := by
  unfold Legal representative
  rw [round_trip]
  exact (dense_legal es).2 h

theorem coordinates_by_edges (F : SingleSchedule.Constants) (d : ℕ) :
    ∃ A k : ℕ,∀ es : List Arc,Degree es → Simple es → Planar es →
      (Catalogue.target F d es).length≤A*(es.length+1)^k := by
  obtain ⟨A,k,cap⟩:=EndpointGeometry.output_bits F d
  refine ⟨A*10^k,2*k,?_⟩
  intro es deg simple planar
  have h:=cap (representative es) (representative_legal es ⟨deg,simple,planar⟩)
  simp only [representative,round_trip,Renaming.dense_target] at h
  have len : (representative es).length+1≤10*(es.length+1)^2 := by
    nlinarith only [representative_bits es,Nat.zero_le es.length]
  change _≤A*((representative es).length+1)^k at h
  calc
    _ ≤ A*(10*(es.length+1)^2)^k := h.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left len k))
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

end MostLikelyDelaunay.EndpointBound
