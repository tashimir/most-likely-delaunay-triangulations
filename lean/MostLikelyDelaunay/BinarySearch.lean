-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BinaryMul
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.BinarySearch
open WordMachine LayoutCode BinaryOps
open CompileUnary (tally)
open CompilePair (pairWord)
open PackedBase (pair_size bit_mono)

abbrev Args := N×N
abbrev Acc := Args×N
def power : Op ℕ N := ⟨fun i=>⟨2^i⟩,Digits.pow2,Digits.pow2_ok⟩
def update (test : Op (Args×N) Bool) : Op (Acc×ℕ) Acc :=
  let key := fst.R.pair (snd.comp power) |>.comp plus
  let cond := (fst.L.pair key).comp test
  fst.L.pair (branch cond key fst.R)

private def op (test : Op (Args×N) Bool) (s : Acc) (i : ℕ) : Acc :=
  let trial:=N.mk (s.2.n+2^i)
  (s.1,if test.val (s.1,trial) then trial else s.2)

private theorem op_val (test : Op (Args×N) Bool) (p : Args) (v : N) (i : ℕ) :
    op test (p,v) i=(p,if test.val (p,N.mk (v.n+2^i)) then N.mk (v.n+2^i) else v) := rfl

private def step (test : Op (Args×N) Bool) :=
  MapEnv.feed CompilePair.join (update test).tm
private theorem one (test : Op (Args×N) Bool) (s : Acc) (i : ℕ) :
    (execute (step test) (enc s) (tally i)).val=enc (op test s i) := by
  rw [step,MapEnv.feed_ok,CompilePair.join_ok]
  exact (update test).run (s,i)

def indices : Op Args (List ℕ) :=
  (((fst.comp DigitList.unpack).comp length).comp LayoutFrameTools.range).comp rev

private def W : FaceCost.P := .times (.k 4) (.plus .var (.k 1))
private def prep : Op Args (Acc×List ℕ) := (var.pair (konst (N.mk 0))).pair indices

def machine (test : Op (Args×N) Bool) := Fold.thenDo prep.tm
    (Fold.thenDo (Fold.machine (step test) W) (Fold.side false))

variable (test : Op (Args×N) Bool) (target : Args→ℕ)
    (law : ∀ p (k:N),0<k.n → (test.val (p,k)=true ↔ k.n≤target p))
include law

private theorem bounded (p : Args) (v : N) (xs : List ℕ) (hv : v.n≤target p) :
    (xs.foldl (op test) (p,v)).1=p ∧ (xs.foldl (op test) (p,v)).2.n≤target p := by
  induction xs generalizing v with
  | nil=>exact ⟨rfl,hv⟩
  | cons i xs ih=>
    rw [List.foldl_cons,op_val]
    split
    · rename_i h
      exact ih _ ((law p _ (by change 0<v.n+2^i;positivity)).mp h)
    · exact ih _ hv

private theorem fill (p : Args) (k : ℕ) (v : N) (low : v.n≤target p) (high : target p<v.n+2^k) :
    ((List.range k).reverse.foldl (op test) (p,v)).2.n=target p := by
  induction k generalizing v with
  | zero => simp;simpa using (show v.n=target p by simp only [pow_zero] at high;omega)
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.foldl_append]
    change ((List.range i).reverse.foldl (op test) (op test (p,v) i)).2.n=_
    rw [op_val]
    have pos : 0<v.n+2^i := by positivity
    split
    · rename_i h
      apply ih _ ((law p _ pos).mp h)
      change target p < v.n+2^i+2^i
      rw [pow_succ] at high;omega
    · rename_i h
      exact ih _ low (lt_of_not_ge (fun r=>h ((law p _ pos).mpr r)))

private theorem fits (p : Args) (bound : target p≤p.1.n) (pre rest : List ℕ) :
    (Fold.state enc tally (pre.foldl (op test) (p,N.mk 0)) rest).length ≤
    W.atN ((Fold.state enc tally (p,N.mk 0) (pre++rest)).length+(pre++rest).length) := by
  let s := pre.foldl (op test) (p,N.mk 0)
  obtain ⟨e,h⟩:=bounded test target law p (N.mk 0) pre (Nat.zero_le _)
  change s.1=p at e
  have hs : s.2.n.bits.length≤p.1.n.bits.length := bit_mono (h.trans bound)
  change (pairWord (pairWord (enc s.1) s.2.n.bits) (CompileLists.pack tally rest)).length ≤
    4*((pairWord (pairWord (enc p) []) (CompileLists.pack tally (pre++rest))).length+(pre++rest).length+1)
  rw [e];change (pairWord (pairWord (pairWord p.1.n.bits p.2.n.bits) s.2.n.bits) _).length≤
    4*((pairWord (pairWord (pairWord p.1.n.bits p.2.n.bits) []) _).length+(pre++rest).length+1)
  simp only [pair_size,List.length_nil,CompileLists.pack_append,List.length_append];omega

theorem exact (bound : ∀ p,target p≤p.1.n) (p : Args) :
    (execute (machine test) (enc p) []).val=(target p).bits := by
  let xs := (List.range p.1.n.bits.length).reverse
  rw [machine,Fold.thenDo,Compose.exact_result,Compose.exact_result,prep.run]
  change (execute _ (execute _ (Fold.state enc tally (p,N.mk 0) xs) []).val []).val=_
  rw [Fold.exact_fold enc tally (op test) (step test) W (one test) _ _ (by
    rintro pre rest h;rw [h];exact fits test target law p (bound p) pre rest)]
  let s := xs.foldl (op test) (p,N.mk 0)
  change (execute _ (pairWord (enc s.1) s.2.n.bits) []).val=_
  rw [Fold.halves]
  apply congrArg Nat.bits
  apply fill test target law p p.1.n.bits.length (N.mk 0) (Nat.zero_le _)
  change target p<0+2^p.1.n.bits.length
  rw [Nat.zero_add,Nat.size_eq_bits_len]
  exact (bound p).trans_lt (Nat.size_le.mp (le_refl _))

end MostLikelyDelaunay.BinarySearch
