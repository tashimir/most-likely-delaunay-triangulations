-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.CellRealizationFamily
import MostLikelyDelaunay.FaceCostGeometry

namespace MostLikelyDelaunay.CellRealizationCost

open GridCurves CellRealization FaceCost FaceCost.Code

instance : Width Cell where
  width c := width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7

def tapeLength : List Cell → ℕ
  | [] => 1
  | c::cs => 5+CompletionBudget.qbits (c.pos.1:ℚ)+CompletionBudget.qbits (c.pos.2:ℚ)+
      CompletionBudget.qbits c.t+tapeLength cs

theorem width_tape (cs : List Cell) : width cs ≤ 3*tapeLength cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have h1 := widthBound (CompletionBudget.qbits_bound (c.pos.1:ℚ))
    have h2 := widthBound (CompletionBudget.qbits_bound (c.pos.2:ℚ))
    have ht := widthBound (CompletionBudget.qbits_bound c.t)
    change width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7+1+width cs ≤ 3*tapeLength (c::cs)
    dsimp only [tapeLength]; omega

private def fieldC (f : Cell → ℚ) (h : ∀ c : Cell, width (f c)≤width c) : Code Cell ℚ :=
  ⟨f,fun c => width c+2,.plus (.times (.k 2) .var) (.k 2),
    fun c => by have := h c; change _ ≤ 2*width c+2; omega⟩

private def gx : Code Cell ℚ := fieldC (fun c => c.pos.1) (fun c => by
  change width (c.pos.1:ℚ) ≤ width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7; omega)

private def gy : Code Cell ℚ := fieldC (fun c => c.pos.2) (fun c => by
  change width (c.pos.2:ℚ) ≤ width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7; omega)

private def param : Code Cell ℚ := fieldC Cell.t (fun c => by
  change width c.t ≤ width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7; omega)

def centreC : Code Cell Point := pair (mul (constC 2) gx) (mul (constC 2) gy)

private def tag (role : Dir → Shape → Dir) (vertical : Bool) : Code Cell ℚ where
  val c := let u := unit (role c.dir c.shape); if vertical then u.2 else u.1
  cost c := width c+32
  cap := .plus .var (.k 33)
  valid c := by
    have small (d : Dir) : width (if vertical then (unit d).2 else (unit d).1)≤1 := by
      cases vertical <;> cases d <;> decide
    have h := small (role c.dir c.shape)
    change width (if vertical then (unit (role c.dir c.shape)).2 else (unit (role c.dir c.shape)).1) +
      (width c+32) ≤ width c+33; omega

private def firstD (d : Dir) (_ : Shape) := d
private def secondD (d : Dir) (s : Shape) := facing d (entry s)
private def thirdD (d : Dir) (s : Shape) := facing d (side s)

private def atPort (f : Dir→Shape→Dir) : Code Cell Point :=
  pair (add (left centreC) (tag f false)) (add (right centreC) (tag f true))

private def cosine : Code Cell ℚ :=
  divQ (sub (constC 1) (mul param param)) (add (constC 1) (mul param param))
private def sine : Code Cell ℚ := divQ (mul (constC 2) param) (add (constC 1) (mul param param))

private def atFourth : Code Cell Point :=
  let displacement (y : Bool) := add (mul cosine (tag firstD y)) (mul sine (tag thirdD y))
  pair (add (left centreC) (displacement false)) (add (right centreC) (displacement true))

private theorem atFourth_value (c : Cell) : atFourth.val c=place c (fourth c.shape c.t) := by
  change shift (centre c.pos)
    ((1-c.t*c.t)/(1+c.t*c.t)*(unit (firstD c.dir c.shape)).1+
     (2*c.t)/(1+c.t*c.t)*(unit (thirdD c.dir c.shape)).1,
     (1-c.t*c.t)/(1+c.t*c.t)*(unit (firstD c.dir c.shape)).2+
     (2*c.t)/(1+c.t*c.t)*(unit (thirdD c.dir c.shape)).2)=_
  apply congrArg (shift (centre c.pos))
  cases c.dir <;> cases c.shape <;>
    apply Prod.ext <;> simp [rotate,fourth,firstD,thirdD,unit,facing,turn,side,sign,pow_two]
  all_goals ring

def fourC : Code Cell (List Point) :=
  consC (atPort firstD) (consC (atPort secondD) (consC (atPort thirdD) (singletonC atFourth)))

theorem fourC_value (c : Cell) : fourC.val c=vertices c := by
  have rot : facing c.dir .east = c.dir := by cases c.dir <;> rfl
  change [shift (centre c.pos) (unit c.dir),shift (centre c.pos) (unit (facing c.dir (entry c.shape))),
    shift (centre c.pos) (unit (facing c.dir (side c.shape))),atFourth.val c]=_
  rw [atFourth_value]
  simp [vertices,localSites,place,rotate_unit,rot]

def construction : Code (List Cell) (List Point × List Point) :=
  pair (compose concatC (mapWith idC (compose fourC sndC)))
    (mapWith idC (compose centreC sndC))

theorem construction_value (cs : List Cell) : construction.val cs = (allSites cs,centres cs) := by
  change ((cs.map (fun c => fourC.val c)).flatten,cs.map (fun c => centre c.pos)) = _
  simp only [fourC_value,allSites,List.flatMap_def,centres]

theorem construction_bits : ∃ A k : ℕ, ∀ cs : List Cell,
    construction.cost cs + CompletionBudget.inputBits (allSites cs) (centres cs) ≤ A*(tapeLength cs+1)^k := by
  obtain ⟨a,k,bnd⟩ := construction.cap.power
  refine ⟨8*(a*4^k),k,fun cs => ?_⟩
  have H := (construction.valid cs).trans (bnd _)
  rw [construction_value] at H
  have m := width_tape cs
  have exp := Nat.pow_le_pow_left (show width cs+1≤4*(tapeLength cs+1) by omega) k
  have bound := H.trans (Nat.mul_le_mul_left a exp)
  rw [mul_pow] at bound
  change width (allSites cs)+width (centres cs)+1+construction.cost cs ≤ _ at bound
  have s := CompletionBudget.output_length (allSites cs)
  have o := CompletionBudget.output_length (centres cs)
  unfold CompletionBudget.inputBits
  rw [Nat.mul_assoc,←Nat.mul_assoc a] at *
  omega

theorem construct_and_complete :
    ∃ C k : ℕ, ∀ cs : List Cell, Routed cs → Parameters cs →
      CompletionTheorem.Specification (allSites cs) (centres cs) ∧
      construction.cost cs+CompletionTheorem.bitTime (allSites cs) (centres cs)
        ≤ C*(tapeLength cs+1)^k := by
  obtain ⟨a,i,geometry⟩ := construction_bits
  obtain ⟨b,j,complete⟩ := complete_from_cells
  refine ⟨a+b*(a+1)^j,max i (i*j),fun cs route params => ?_⟩
  obtain ⟨spec,time⟩ := complete cs route params
  refine ⟨spec,?_⟩
  let N := tapeLength cs+1
  let M := CompletionBudget.inputBits (allSites cs) (centres cs)
  have pos : 0<N := by dsimp [N]; omega
  have g : construction.cost cs+M ≤ a*N^i := geometry cs
  have grow : M+1 ≤ (a+1)*N^i := by
    have := Nat.one_le_pow i N pos
    rw [Nat.add_mul,one_mul]; omega
  have run : CompletionTheorem.bitTime (allSites cs) (centres cs) ≤ (b*(a+1)^j)*N^(i*j) := by
    apply time.trans ((Nat.mul_le_mul_left b (Nat.pow_le_pow_left grow j)).trans_eq ?_)
    rw [mul_pow,pow_mul,Nat.mul_assoc]
  rw [Nat.add_mul]
  exact Nat.add_le_add ((show construction.cost cs≤a*N^i by omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..))))
    (run.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..))))

end MostLikelyDelaunay.CellRealizationCost
