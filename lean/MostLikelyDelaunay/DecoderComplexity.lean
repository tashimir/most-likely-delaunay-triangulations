-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.DecoderWidth

namespace MostLikelyDelaunay.DecoderComplexity
open DecoderBits DecoderProgram DecoderOracle DecoderFaces DecoderTape
open SingleSchedule CandidateTemplate GridSparseLabels GridSparseLabelBits GridEdgeListProducer

private def power (q : FaceCost.P) : ℕ→FaceCost.P
  | 0 => .k 1
  | n+1 => .times (power q n) q

private theorem value (q : FaceCost.P) (n x : ℕ) : (power q n).atN x=q.atN x^n := by
  induction n with
  | zero => simp [power,FaceCost.P.atN]
  | succ n ih => simp [power,FaceCost.P.atN,ih,pow_succ]

private theorem face_range {n : ℕ} {T : Finset (Finset (Fin n))} {fs : List Face}
    (enc : faceSet fs=T.map (carry (number n))) (f : Face) (hin : f∈fs) (x : ℕ) (hx : x∈labels f) : x≤n := by
  have mem : DecoderBits.set f∈faceSet fs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hin,rfl⟩)
  rw [enc] at mem
  obtain ⟨F,_,eq⟩:=Finset.mem_map.mp mem
  have contains : x∈(carry (number n)) F:=eq ▸ List.mem_toFinset.mpr hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp contains
  exact i.isLt.le

attribute [local irreducible] Enumerated.sites Enumerated.table GridSparseLabels.names
  Probability.rows SingleConcreteChart.vertex SingleSchedule.bound SingleSchedule.count

theorem polynomial (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C d : ℕ,∀ raw : List Arc,∀ A : Template raw,∀ T : Reduction.Faces (Enumerated.sites raw (bound F raw)).length,
      ∀ fs : List Face,faceSet fs=T.map (carry (number _)) →
      fs.length≤(Enumerated.sites raw (bound F raw)).length.choose 3 →
      let order:=List.finRange (Enumerated.table (bound F raw)).length
      let bs:=dictionary A order
      let w:=width fs raw bs
      (run w fs raw bs).cost≤C*(inputBits raw+1)^d := by
  obtain ⟨c,d,h⟩:=CapSize.polynomial_bits F he hc
  let l : FaceCost.P:=.plus .var (.k 1)
  let base : FaceCost.P:=.times (.k c) (power l d)
  let total : FaceCost.P:=.plus (.plus (.times (.k 2) .var) (.times (.k 9) base)) (.k 4)
  let wide : FaceCost.P:=.times (.k 500) (power (.plus total (.k 1)) 5)
  let cost : FaceCost.P:=.times (.k 10000) (power (.plus wide (.k 1)) 4)
  obtain ⟨C,degree,upper⟩:=cost.power
  refine ⟨C,degree,?_⟩
  intro raw A T fs enc len order bs w
  let b:=bound F raw
  let i:=inputBits raw
  let M:=count A b
  let n:=(Enumerated.sites raw b).length
  let blocks:=(Enumerated.table b).length
  let k:=total.atN i
  have kb : k=2*i+9*(c*(i+1)^d)+4 := by simp only [k,total,base,l,value,FaceCost.P.atN]
  have recorded : b+blocks+M≤c*(i+1)^d := h raw A
  have numberSites : n≤8*M+4 := CapSize.sites_le A b
  have nk : n≤k := by omega
  have input : inputBits raw≤k := by change i≤k;omega
  have v := (GridSparsePipeline.input_fits raw).2.1
  have vk : (names raw).length≤k:=v.trans (by change 2*i≤k;omega)
  have mk : M≤k := by omega
  have bk : order.length≤k := by change (List.finRange blocks).length≤k;rw [List.length_finRange];omega
  have fc : fs.length≤k^3:=len.trans ((Nat.choose_le_pow n 3).trans (Nat.pow_le_pow_left nk 3))
  have widthBound : w≤500*(k+1)^5 :=
    DecoderWidth.width_bound A nk input mk vk order bk fs fc (face_range enc)
  have binary:=(DecoderTape.polynomial fs raw bs).2
  apply (binary.trans (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (Nat.add_le_add_right widthBound 1) 4))).trans
  simpa only [cost,wide,FaceCost.P.atN,value,k] using upper i

theorem modal_decoder (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C d : ℕ,∀ raw : List Arc,∀ A : Template raw, (raw++raw.map Prod.swap).Nodup →
      let n:=(Enumerated.sites raw (bound F raw)).length
      ∀ (ν : MeasureTheory.Measure ℂ) [MeasureTheory.IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
        (T : Reduction.Faces n),Reduction.Modal ν y T →
      ∀ fs : List Face,faceSet fs=T.map (carry (number _)) → (fs.map DecoderBits.set).Nodup →
      let order:=List.finRange (Enumerated.table (bound F raw)).length
      let bs:=DecoderOracle.dictionary A order
      let w:=width fs raw bs
      (run w fs raw bs).val.toFinset=SingleConcreteChart.answer A order T ∧
        (run w fs raw bs).cost≤C*(inputBits raw+1)^d := by
  obtain ⟨c,d,bd⟩:=polynomial F he hc
  refine ⟨c,d,?_⟩
  intro raw A simple n ν _ y T modal fs enc nd order bs w
  obtain ⟨rep,_,cnt,triples,_⟩:=DecoderEncoding.modal_encoding ν y modal
  have num : (faceSet fs).card=fs.length := by
    simpa only [faceSet,List.length_map] using List.toFinset_card_of_nodup nd
  rw [enc,Finset.card_map] at num
  have len := num.symm.trans_le (cnt ▸ triples)
  exact ⟨(DecoderOracle.decode A simple order T fs enc).1,bd raw A T fs enc len⟩

end MostLikelyDelaunay.DecoderComplexity
