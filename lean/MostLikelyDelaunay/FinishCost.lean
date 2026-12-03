-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCostRational
import MostLikelyDelaunay.RationalClearanceGridBits

namespace MostLikelyDelaunay.FinishCost

open GridCurves RationalClearanceBits FaceCost FaceCost.Code
abbrev BoxData := Point × ℚ
abbrev Selector := Code (List Point × Point × ℚ) Point

def boxes (bs : List BoxData) := bs.map fun b => CompletionBoxes.Box.mk b.1 b.2

def loop (sel : Selector) (ps : List Point) : List BoxData → List Point
  | [] => ps
  | b::bs => loop sel (sel.val (ps,b)::ps) bs

def charge (sel : Selector) (ps : List Point) : List BoxData → ℕ
  | [] => width ps+1
  | b::bs => sel.cost (ps,b)+width (ps,b)+width (sel.val (ps,b))+3+
               charge sel (sel.val (ps,b)::ps) bs

theorem loop_val (sel : Selector) (ok : ∀ ps p r, sel.val (ps,p,r) = GenericPlacement.select ps.toFinset p r)
    (ps : List Point) (bs : List BoxData) :
    (loop sel ps bs).toFinset = CompletionBoxes.finish ps.toFinset (boxes bs) := by
  induction bs generalizing ps with
  | nil => rfl
  | cons b bs ih =>
    rw [loop,ih,List.toFinset_cons,ok]; rfl

private def capPoint (n : ℕ) := 4*n+4*(n^3+2)+5
private def capList (n : ℕ) := n*(capPoint n+1)+1
private def ptP : P := .plus (.plus (.times (.k 4) .var)
  (.times (.k 4) (.plus (powP .var 3) (.k 2)))) (.k 5)
private def listP : P := .plus (.times .var (.plus ptP (.k 1))) (.k 1)

private theorem point_le {ps : List Point} {b : BoxData} {n : ℕ}
    (len : ps.length≤n) (bd : width b≤n) :
    width (GenericPlacement.select ps.toFinset b.1 b.2) ≤ capPoint n := by
  change width b.1.1+width b.1.2+1+width b.2+1 ≤ n at bd
  have widen {q : ℚ} (h : width q≤n) : bounded q n :=
    (ratBound q).trans (Nat.pow_le_pow_right (by decide : 0<2) h)
  have hgrid : GenericPlacement.width ps.toFinset+1 ≤ 2^(n^3+2) := by
    have card := Nat.pow_le_pow_left ((List.toFinset_card_le (l:=ps)).trans len) 3
    unfold GenericPlacement.width
    exact (show ps.toFinset.card^3+1+1 ≤ n^3+2 by omega).trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have res := RationalClearanceGridBits.selected_bound ps.toFinset
    (show pointBound b.1 n from ⟨widen (by omega),widen (by omega)⟩)
    (show bounded b.2 n from widen (by omega)) hgrid
  have x := widthBound res.1; have y := widthBound res.2
  change width _ + width _+1 ≤ _
  unfold capPoint; omega

private def argP := P.plus (.plus listP .var) (.k 1)
private def stepP (sel : Selector) := P.plus (.plus (.comp sel.cap argP) argP) (.plus ptP (.k 3))
private def loopP (sel : Selector) := P.plus (.times .var (stepP sel)) (.plus (.times (.k 2) listP) (.k 1))

def runC (sel : Selector) (ok : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r) :
    Code (List Point × List BoxData) (List Point) where
  val x := loop sel x.1 x.2
  cost x := charge sel x.1 x.2
  cap := loopP sel
  valid x := by
    let n := width x
    let a := capList n+n+1
    let step := sel.cap.atN a+a+capPoint n+3
    have inv (ps : List Point) (bs : List BoxData) (cnt : ps.length+bs.length≤n)
        (hp : ∀ p∈ps, width p≤capPoint n) (hb : ∀ b∈bs, width b≤n) :
        width (loop sel ps bs)+charge sel ps bs ≤ bs.length*step+2*capList n+1 := by
      have len : ps.length≤n := by omega
      have wl : width ps≤capList n :=
        (listWidth_bound ps _ hp).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
      induction bs generalizing ps with
      | nil => change width ps+(width ps+1)≤0*step+2*capList n+1; omega
      | cons b bs ih =>
        have bw := hb b (by simp)
        have new := point_le (b:=b) len bw
        rw [← ok ps b.1 b.2] at new
        let z := sel.val (ps,b)
        have zle : width z≤capPoint n := new
        have hn : (z::ps).length+bs.length≤n := by simp only [List.length_cons] at *; omega
        have H : ∀ p∈z::ps,width p ≤capPoint n := by
          intro p h; rcases List.mem_cons.mp h with rfl|h <;> first | exact zle | exact hp _ h
        have ln : (z::ps).length≤n := by omega
        have wn := (listWidth_bound (z::ps) _ H).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ln) 1)
        have tail := ih (z::ps) hn H (fun t ht => hb t (.tail _ ht)) ln wn
        have inp : width (ps,b) ≤ a := by change width ps+width b+1 ≤ capList n+n+1; omega
        have sc := (sel.valid (ps,b)).trans (sel.cap.monotone inp)
        have tick : sel.cost (ps,b)+width (ps,b)+width z+3 ≤ step := by dsimp only [step]; omega
        change width (loop sel (z::ps) bs)+(sel.cost (ps,b)+width (ps,b)+width z+3+
          charge sel (z::ps) bs) ≤ (bs.length+1)*step+2*capList n+1
        rw [Nat.add_mul,one_mul]; omega
    have lengths : x.1.length+x.2.length≤n := by
      have := length_le_width x.1; have := length_le_width x.2
      change _ ≤ width x.1+width x.2+1; omega
    have h := inv x.1 x.2 lengths (fun p hp => by
      have := width_le_of_mem hp
      dsimp only [capPoint,n]
      change width p ≤ 4*(width x.1+width x.2+1)+_+5; omega)
      (fun b hb => by have := width_le_of_mem hb; change width b≤width x.1+width x.2+1; omega)
    have len : x.2.length≤n := by omega
    have bound := h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right step len) _) 1)
    simpa only [loopP,stepP,argP,listP,ptP,P.atN,powP_at,step,a,capList,capPoint,Nat.add_assoc] using bound

end MostLikelyDelaunay.FinishCost
