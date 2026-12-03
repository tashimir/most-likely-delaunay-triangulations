-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplingSchedule
import MostLikelyDelaunay.Trial
import MostLikelyDelaunay.FaceFallback
import MostLikelyDelaunay.HistogramKeys
import MostLikelyDelaunay.HistogramTransport

namespace MostLikelyDelaunay.SamplingMachine
open LayoutCode Sites Planar SampleSize WordMachine

abbrev input {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ) := SamplingSchedule.input c v ε δ

def core : Op SamplingSchedule.Args Trial.Key :=
  let plan:=SamplingSchedule.plan
  let chunks:=(plan.R.pair snd).comp BlockWindow.chunks
  let samples:=(plan.L.pair chunks).comp Trial.trial.mapE
  let fallback:=(fst.L.comp length).comp FaceFallback.backup
  (fallback.pair samples).comp Histogram.faces

theorem core_ok {s : ℕ} (c : Centres s) (v : Columns s)
    {ε δ : ℚ} (he:0<ε) (het:ε≤1) (hd:0<δ) (hdt:δ<1)
    (w : FairCoins.Tape (draws ε δ*(SeedDim s*indexBits (s+1) ε))) :
    core.val (SamplingSchedule.input c v ε δ,List.ofFn w)=
      Faces.code (s+1) (output c v ε δ w) := by
  let k:=indexBits (s+1) ε
  let m:=draws ε δ
  let rows:=CoinSampling.draws m (rounded c v ε) w

  simp only [core,Op.L,Op.R,Op.comp,Op.mapE,Op.pair,fst,snd,length]
  rw [SamplingSchedule.plan_val c v he het hd hdt w,BlockWindow.chunks_exact,List.map_ofFn]
  have len:(sites c v).length=s+1 := List.length_ofFn
  simp only [SamplingSchedule.input, len,FaceFallback.backup_eq,Histogram.faces_val]
  have mapped : (List.ofFn fun i=>Trial.trial.val ((sites c v,k,bins (s+1) ε),
      List.ofFn (CoinSampling.blocks m (SeedDim s*k) w i)))=
      rows.map (Option.map (Faces.code (s+1))) := by
    unfold rows CoinSampling.draws
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact Trial.trial_val c v ε _
  simp only [Function.comp_def]
  rw [mapped]
  apply Histogram.validMode_map _ Fallback.Valid
  · intro a ha b hb h;exact Faces.code_inj ha hb h
  · rw [backup_eq];exact Fallback.valid_fallback _
  · intro t ht
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp ht
    change rounded c v ε _=some t at hi
    rw [rounded,RationalOutput.correct] at hi
    exact Fallback.valid_observed _ hi

private def encodeSeed := PrecisionWords.mk (Fold.side true)
  (Fold.thenDo (Fold.side false) DigitList.machine)

def machine : Machine := MapEnv.feed CompilePair.join (Fold.thenDo encodeSeed core.tm)

theorem words (a : Data) (r : Word) :
    (execute machine (enc a) r).val=enc (core.val (a,r)) := by
  rw [machine,MapEnv.feed_ok,CompilePair.join_ok,Fold.thenDo,Compose.exact_result,
    encodeSeed,PrecisionWords.mk_ok,Fold.thenDo,Compose.exact_result,
    Fold.halves,Fold.halves,DigitList.digits]
  exact core.run (a,r)

theorem exact_run {s : ℕ} (c : Centres s) (v : Columns s)
    {ε δ : ℚ} (he:0<ε) (het:ε≤1) (hd:0<δ) (hdt:δ<1)
    (w : FairCoins.Tape (draws ε δ*(SeedDim s*indexBits (s+1) ε))) :
    (execute machine (enc (SamplingSchedule.input c v ε δ)) (List.ofFn w)).val=
      enc (Faces.code (s+1) (output c v ε δ w)) := by
  rw [words,core_ok c v he het hd hdt]

end MostLikelyDelaunay.SamplingMachine
