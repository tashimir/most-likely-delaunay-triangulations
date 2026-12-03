-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.DigitList

namespace MostLikelyDelaunay.BinaryMul
open WordMachine LayoutCode BinaryOps
open CompileLists (pack)
open CompileUnary (flag)
open PackedBase (pair_size)

abbrev Acc := N×N
private def op (p : Acc) (b : Bool) : Acc :=
  (⟨if b then p.1.n+p.2.n else p.1.n⟩,⟨p.2.n+p.2.n⟩)

private def update : Op (Acc×Bool) Acc :=
  let v : Op (Acc×Bool) (Acc×Bool) := var
  (branch v.R ((v.L.L.pair v.L.R).comp plus) v.L.L).pair
    ((v.L.R.pair v.L.R).comp plus)

private def step := MapEnv.feed CompilePair.join update.tm

private theorem step_ok (p : Acc) (b : Bool) :
    (execute step (enc p) (flag b)).val=enc (op p b) := by
  rw [step,MapEnv.feed_ok,CompilePair.join_ok]
  have h := update.run (p,b)
  cases b <;> exact h

private theorem sum (xs : Word) (p : Acc) :
    (xs.foldl op p).1.n=p.1.n+p.2.n*PackedAdd.value xs := by
  induction xs generalizing p with
  | nil => simp [PackedAdd.value]
  | cons b xs ih =>
    rw [List.foldl_cons,ih]
    cases b <;> simp [op,PackedAdd.value,Nat.bit] <;> ring

private theorem shifted (xs : Word) (p : Acc) :
    (xs.foldl op p).2.n=p.2.n*2^xs.length := by
  induction xs generalizing p with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,pow_succ]
    change (p.2.n+p.2.n)*_=_
    ring

private theorem below (xs : Word) (p : Acc) (h : p.1.n≤p.2.n) :
    (xs.foldl op p).1.n≤(xs.foldl op p).2.n := by
  induction xs generalizing p with
  | nil => exact h
  | cons b xs ih =>
    apply ih (op p b)
    change (if b then _ else _)≤p.2.n+p.2.n
    cases b <;> simp <;> omega

private def W : FaceCost.P := .times (.k 12) (.plus .var (.k 1))
private def init (b : N) : Acc := (⟨0⟩,b)

private theorem space (pre rest : Word) (b : N) :
    (Fold.state enc flag (pre.foldl op (init b)) rest).length≤
      W.atN ((Fold.state enc flag (init b) (pre++rest)).length+(pre++rest).length) := by
  let p := pre.foldl op (init b)
  have k : p.2.n = b.n*2^pre.length := shifted pre (init b)
  have kb : p.2.n.bits.length ≤ b.n.bits.length+pre.length := by
    rw [k,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp (le_refl b.n.size)) (by positivity)
  have sb := PackedBase.bit_mono (below pre (init b) (Nat.zero_le _))
  change p.1.n.bits.length≤p.2.n.bits.length at sb
  change (CompilePair.pairWord (CompilePair.pairWord p.1.n.bits p.2.n.bits)
      (pack flag rest)).length≤12*((CompilePair.pairWord (CompilePair.pairWord [] b.n.bits)
      (pack flag (pre++rest))).length+(pre++rest).length+1)
  simp only [pair_size,List.length_nil,CompileLists.pack_append,List.length_append]
  omega

private def prepare : Op (N×N) (Acc×List Bool) :=
  ((konst (N.mk 0)).pair snd).pair (fst.comp DigitList.unpack)
private def machine := Fold.thenDo prepare.tm
    (Fold.thenDo (Fold.machine step W) (Fold.side true))

theorem multiplies (a b : N) :
    (execute machine (enc (a,b)) []).val=(a.n*b.n).bits := by
  rw [machine,Fold.thenDo,Compose.exact_result,Compose.exact_result,prepare.run]
  change (execute _ (execute _ (Fold.state enc flag (init b) a.n.bits) []).val []).val=_
  rw [Fold.exact_fold enc flag op step W step_ok _ _ (by rintro pre rest h;rw [h];exact space pre rest b)]
  let p := a.n.bits.foldl op (init b)
  have h : p.1.n=a.n*b.n := by
    rw [show p.1.n=(init b).1.n+(init b).2.n*PackedAdd.value a.n.bits from sum _ _,PackedAdd.read_bits]
    change 0+b.n*a.n=a.n*b.n
    simp [Nat.mul_comm]
  change (execute _ (CompilePair.pairWord p.1.n.bits p.2.n.bits) []).val=_
  rw [Fold.halves]
  exact congrArg Nat.bits h

def product : Op (N×N) N := ⟨fun p=>⟨p.1.n*p.2.n⟩,machine,fun p=>multiplies p.1 p.2⟩

end MostLikelyDelaunay.BinaryMul
