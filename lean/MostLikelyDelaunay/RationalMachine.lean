-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CanonicalFraction
import MostLikelyDelaunay.MarkCircle
import MostLikelyDelaunay.MarkExtrema

namespace MostLikelyDelaunay.RationalMachine
open WordMachine LayoutCode BinaryOps SiteFractions
open SiteRead (fraction reads)

instance : Rep ℚ := ⟨fun q=>enc (fraction q)⟩

def physical : Op ℚ Frac :=
  ⟨fraction,BuildCircuit.input.machine,fun q=>BuildCircuit.input.correct (enc q)⟩

def norm : Op Frac Frac :=
  CanonicalFraction.parts.comp
    (((branch fst ((konst (N.mk 0)).pair snd.L) (snd.L.pair (konst (N.mk 0)))).pair snd.R))

theorem norm_val (f : Frac) (h : proper f) : norm.val f=fraction (val f) := by
  change (let a:=CanonicalFraction.parts.val f
          (if a.1 then (N.mk 0,a.2.1) else (a.2.1,N.mk 0),a.2.2))=_
  rw [CanonicalFraction.reduced f h]
  simp only [fraction,decide_eq_true_eq]

def lift [Rep α] (a : Op α Frac) (f : α→ℚ)
    (ok : ∀ x,proper (a.val x) ∧ val (a.val x)=f x) : Op α ℚ where
  val:=f
  tm:=(a.comp norm).tm
  run x:=by rw [(a.comp norm).run];change enc (norm.val (a.val x))=enc (fraction (f x))
            rw [norm_val _ (ok x).1,(ok x).2]

def asRat : Op Frac ℚ := lift (branch (Op.test injectN snd (konst (N.mk 0)) (konst true) (konst false))
    (konst (whole 0 0)) var) val (by
  intro x;by_cases h:x.2.n=0
  · have e : x.2=N.mk 0:=congrArg N.mk h
    simp [branch,Op.test,snd,var,konst,e,val,proper,whole]
  · have e : x.2≠N.mk 0:=fun k=>h (congrArg N.n k)
    simpa [branch,Op.test,snd,var,konst,e] using (show proper x ∧ val x=val x from ⟨h,rfl⟩))

variable {α : Type} [Rep α]
def add (a b : Op α ℚ) := lift (addF native (a.comp physical) (b.comp physical)) (fun x=>a.val x+b.val x) (by
  intro x
  have h:=reads (a.val x);have k:=reads (b.val x)
  exact ⟨(add_ok ..).2 ⟨h.1,k.1⟩,(add_val _ _ _ _ h.1 k.1).trans (congrArg₂ HAdd.hAdd h.2 k.2)⟩)
def neg (a : Op α ℚ) := lift (negF (a.comp physical)) (fun x=> -a.val x) (by
  intro x;have h:=reads (a.val x);exact ⟨h.1,(neg_val ..).trans (congrArg Neg.neg h.2)⟩)
def sub (a b : Op α ℚ) : Op α ℚ :=
  let c:=add a (neg b)
  ⟨fun x=>a.val x-b.val x,c.tm,fun x=>by rw [c.run];exact congrArg enc (sub_eq_add_neg ..).symm⟩
def mul (a b : Op α ℚ) := lift (mulF native (a.comp physical) (b.comp physical)) (fun x=>a.val x*b.val x) (by
  intro x;have h:=reads (a.val x);have k:=reads (b.val x)
  exact ⟨(mul_ok ..).2 ⟨h.1,k.1⟩,(mul_val ..).trans (congrArg₂ HMul.hMul h.2 k.2)⟩)
def divQ (a b : Op α ℚ) := lift (MarkCircle.divide (a.comp physical) (b.comp physical)) (fun x=>a.val x/b.val x) (by
  intro x;have h:=reads (a.val x);have k:=reads (b.val x)
  have d:=MarkCircle.division (a.comp physical) (b.comp physical) x h.1 k.1
  exact ⟨d.1,d.2.trans (congrArg₂ HDiv.hDiv h.2 k.2)⟩)

def leQ (a b : Op α ℚ) : Op α Bool where
  val x:=decide (a.val x≤b.val x)
  tm:=((a.comp physical).pair (b.comp physical) |>.comp MarkExtrema.leF).tm
  run x:=by
    rw [((a.comp physical).pair (b.comp physical) |>.comp MarkExtrema.leF).run]
    change enc (MarkExtrema.leF.val (fraction _,fraction _))=_
    rw [MarkExtrema.leF_val _ _ (reads _).1 (reads _).1,(reads _).2,(reads _).2]

def ltQ (a b : Op α ℚ) : Op α Bool :=
  let c:=branch (leQ b a) (konst false) (konst true)
  ⟨fun x=>decide (a.val x<b.val x),c.tm,fun x=>by
    rw [c.run]
    change enc (if decide (b.val x≤a.val x) then false else true)=enc (decide (a.val x<b.val x))
    by_cases h : b.val x≤a.val x
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]⟩
def minQ (a b : Op α ℚ) : Op α ℚ :=
  let c:=branch (leQ a b) a b
  ⟨fun x=>min (a.val x) (b.val x),c.tm,fun x=>by
    rw [c.run]
    change enc (if decide (a.val x≤b.val x) then a.val x else b.val x)=enc (min (a.val x) (b.val x))
    simp only [decide_eq_true_eq,min_def]⟩
def absQ (a : Op α ℚ) : Op α ℚ :=
  let c:=branch (leQ (konst 0) a) a (neg a)
  ⟨fun x=>|a.val x|,c.tm,fun x=>by
    rw [c.run]
    change enc (if decide (0≤a.val x) then a.val x else -a.val x)=enc |a.val x|
    by_cases h : 0≤a.val x
    · simp [h,abs_of_nonneg h]
    · simp [h,abs_of_neg (lt_of_not_ge h)]⟩

end MostLikelyDelaunay.RationalMachine
