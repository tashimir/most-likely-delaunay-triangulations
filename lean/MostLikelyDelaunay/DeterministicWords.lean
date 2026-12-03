-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Enumeration
import MostLikelyDelaunay.SamplingMachine
import Mathlib.Data.List.FinRange

namespace MostLikelyDelaunay.DeterministicWords
open WordMachine (Word)
open FairCoins Planar SampleSize Reduction

def expand (xs : List Word) := xs.map (false :: ·) ++ xs.map (true :: ·)
def words : ℕ → List Word
  | 0 => [[]]
  | k+1 => expand (words k)

theorem length (k : ℕ) : (words k).length=2^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [words,expand,ih,pow_succ,Nat.mul_two]

theorem mem_words (w : Word) (k : ℕ) : w∈words k ↔ w.length=k := by
  induction k generalizing w with
  | zero=>simp [words]
  | succ k ih=>
    cases w with
    | nil=>simp [words,expand]
    | cons b w=>cases b <;> simp [words,expand,ih]

theorem nodup (k : ℕ) : (words k).Nodup := by
  induction k with
  | zero=>simp [words]
  | succ k ih=>
    apply List.nodup_append'.mpr
    refine ⟨ih.map (fun _ _ h=>(List.cons.inj h).2),ih.map (fun _ _ h=>(List.cons.inj h).2),?_⟩
    intro x hx hy
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨b,_,eqn⟩:=List.mem_map.mp hy
    cases eqn

def allTapes (k : ℕ) := List.ofFn (fun i : Fin (2^k) => (QuantileBits.numeral k).symm i)

theorem perm (k : ℕ) : (words k).Perm ((allTapes k).map List.ofFn) := by
  let f := fun i : Fin (2^k)=>List.ofFn ((QuantileBits.numeral k).symm i)
  have eqn : (allTapes k).map List.ofFn=(List.finRange _).map f := by rw [allTapes,List.map_ofFn,←List.ofFn_eq_map];rfl
  rw [eqn]
  apply (List.perm_ext_iff_of_nodup (nodup k) ((List.nodup_finRange _).map ?_)).mpr
  · intro w
    rw [mem_words,List.mem_map]
    constructor
    · intro size
      let t : Tape k:=fun i=>w.get (i.cast size.symm)
      refine ⟨QuantileBits.numeral k t,List.mem_finRange _,?_⟩
      simp only [f,Equiv.symm_apply_apply]
      apply List.ext_getElem
      · simpa using size.symm
      · intro i _ _
        simp [t]
    · rintro ⟨i,_,rfl⟩
      exact List.length_ofFn
  · intro i j h
    apply (QuantileBits.numeral k).symm.injective
    exact List.ofFn_injective h

def runKeys {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :=
  (allTapes (SeedDim s * indexBits (s+1) ε)).map (rounded c v ε)

theorem equal_multiset {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    (runKeys c v ε).Perm (Enumeration.rows c v (bins (s+1) ε)) := by
  let m:=SeedDim s
  let k:=indexBits (s+1) ε
  let q:=2^k
  let e : Fin (2^(m*k)) ≃ Fin (q^m) :=
    ((QuantileBits.numeral (m*k)).symm.trans (QuantileBits.indices m k)).trans finFunctionFinEquiv
  let f := fun j : Fin (q^m)=>Grid.cell c v q (finFunctionFinEquiv.symm j)
  have eqn : runKeys c v ε=((List.finRange _).map e).map f := by
    simp only [runKeys,allTapes,List.map_ofFn,←List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext i
    change Grid.cell c v q (QuantileBits.indices m k ((QuantileBits.numeral (m*k)).symm i))=f (e i)
    simp [f,e]
  rw [eqn]
  have permIdx : ((List.finRange _).map e).Perm (List.finRange _) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective) (List.nodup_finRange _)).mpr
    intro i
    simpa only [List.mem_map,List.mem_finRange,true_and,iff_true] using e.surjective i
  exact (permIdx.map f).trans (by rw [←List.ofFn_eq_map]; rfl)

def readTape (k : ℕ) (w : Word) : Tape k := fun i=>w[i.val]?.getD false

theorem read_ofFn {k : ℕ} (w : Tape k) : readTape k (List.ofFn w)=w := by
  funext i
  simp [readTape,i.isLt]

theorem ofFn_read {k : ℕ} {w : Word} (hw : w.length=k) : List.ofFn (readTape k w)=w := by
  apply List.ext_getElem
  · simpa using hw.symm
  · intro i _ hi
    simp [readTape,List.getElem?_eq_getElem hi]

def results {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :=
  let d:=SeedDim s*indexBits (s+1) ε
  (words d).map (fun w=>rounded c v ε (readTape d w))

theorem results_perm {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    (results c v ε).Perm (Enumeration.rows c v (bins (s+1) ε)) := by
  let d:=SeedDim s*indexBits (s+1) ε
  have first:=(perm d).map (fun w=>rounded c v ε (readTape d w))
  apply first.trans
  simpa only [runKeys,d,List.map_map,Function.comp_def,read_ofFn] using equal_multiset c v ε

def winner {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :=
  EmpiricalSelection.validMode (results c v ε) (backup s)

theorem valid_row {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) (t)
    (ht : some t∈results c v ε) : Fallback.Valid t := by
  obtain ⟨w,_,hit⟩:=List.mem_map.mp ht
  exact Fallback.valid_observed _ (by rw [←RationalOutput.correct];exact hit)

theorem winner_valid {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    Fallback.Valid (winner c v ε) := by
  unfold winner
  rw [backup_eq]
  exact Fallback.valid_selected _ (valid_row c v ε)

theorem winner_additive {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε)
    (hs : ε≤1) :
    TypeMaximum.optimum (GaussianBins.probability (original c v))-(ε:ℝ)≤
      GaussianBins.probability (original c v) (winner c v ε) := by
  let p:=GaussianBins.probability (original c v)
  let q:=bins (s+1) ε
  let f (t : Faces (s+1)):=((results c v ε).count (some t):ℝ)/(q:ℝ)^SeedDim s
  have hq : 2≤q := by
    apply (by decide : 2≤2^1).trans
    exact Nat.pow_le_pow_right (by decide) (SamplingLimits.pos_index (by omega) he hs)
  have err (t : Faces (s+1)) : |p t-f t| ≤ ((s+1:ℕ):ℝ)^4/q := by
    have e:=(results_perm c v ε).count_eq (some t)
    dsimp only [f]
    rw [e,←Enumeration.frequency c v hq]
    exact Grid.grid_error c v hq {some t}
  obtain ⟨t,_,atMax⟩:=(TypeMaximum.types (s+1)).exists_mem_eq_sup' (TypeMaximum.nonempty_types _) p
  have best : f t≤f (winner c v ε) := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (EmpiricalSelection.valid_maximizes (results c v ε) (backup s) t)) (by positivity)
  have h1:=(abs_le.mp (err t)).2
  have h2:=(abs_le.mp (err (winner c v ε))).1
  have scale := (bins_spec (s+1) ε (indexBits (s+1) ε)).1 le_rfl
  have pos : (0:ℝ)<q := by positivity
  have str : 4*((s+1:ℕ):ℝ)^4 ≤ (q:ℝ)*(ε:ℝ) := by exact_mod_cast (div_le_iff₀ he).mp scale
  have rel : 4*((s+1:ℕ):ℝ)^4/(q:ℝ)≤(ε:ℝ) :=
    (div_le_iff₀ pos).mpr (str.trans_eq (mul_comm _ _))
  change TypeMaximum.optimum p-(ε:ℝ)≤p _
  rw [show TypeMaximum.optimum p=p t from atMax]
  rw [mul_div_assoc] at rel
  linarith only [h1,h2,best,rel,show 0≤((s+1:ℕ):ℝ)^4/q by positivity]

end MostLikelyDelaunay.DeterministicWords
