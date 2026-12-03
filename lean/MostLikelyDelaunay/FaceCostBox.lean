-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCostRay
import MostLikelyDelaunay.FaceCostSelect

namespace MostLikelyDelaunay.FaceCost
open GridCurves RationalClearance RationalClearanceBits CompletionBoxes VoronoiSegment
open Code

abbrev BoxData := Point × ℚ
def pack (b : Box) : BoxData := (b.centre,b.radius)
def unpack (b : BoxData) : Box := ⟨b.1,b.2⟩

variable {α : Type} [Width α]

def hubC (cs vs : Code α (List Point)) (a b c : Code α Point) : Code α Point :=
  let cen := centroidC a b c
  compose selectC (pair (anchorsC vs cs) (pair cen (sideR cen a b c)))

theorem hubC_val (cs vs : Code α (List Point)) (a b c : Code α Point) (x : α) :
    (hubC cs vs a b c).val x =
      FaceHub.choose (vs.val x).toFinset (cs.val x).toFinset (a.val x) (b.val x) (c.val x) := by
  let cen := centroidC a b c
  change selectC.val ((anchorsC vs cs).val x,cen.val x,(sideR cen a b c).val x) = _
  rw [selectC_val,anchorsC_val,sideR_val]; rfl

def moveC (base : Code α BoxData) (v : Code α Point) (t : Code α ℚ) : Code α BoxData :=
  let h := left base
  pair (pair (add (left h) (mul t (sub (left v) (left h))))
             (add (right h) (mul t (sub (right v) (right h)))))
       (mul (sub (constC 1) t) (right base))

theorem moveC_val (base : Code α BoxData) (v : Code α Point) (t : Code α ℚ) (x : α) :
    (moveC base v t).val x = pack (BoxTransport.move (unpack (base.val x)) (v.val x) (t.val x)) := rfl

def carryC (cs vs : Code α (List Point)) (base : Code α BoxData) : Code α BoxData :=
  let pair? := findPairC cs vs (left base)
  let base' := compose base fstC
  let v := right sndC
  let time := timeC (compose cs fstC) (left sndC) (left base') v
  optionC pair? base (thenPair time (moveC (compose base' fstC) (compose v fstC) sndC))

theorem carryC_val (cs vs : Code α (List Point)) (base : Code α BoxData) (x : α) :
    (carryC cs vs base).val x = pack (PolygonBox.carry (cs.val x) (vs.val x) (unpack (base.val x))) := by
  let f := findPairC cs vs (left base)
  let base' : Code (α × (Point × Point)) BoxData := compose base fstC
  let c : Code (α × (Point × Point)) Point := left sndC
  let v : Code (α × (Point × Point)) Point := right sndC
  let t := timeC (compose cs fstC) c (left base') v
  simp only [carryC,optionC,findPairC_val,PolygonBox.carry]
  rw [show (left base).val x = (base.val x).1 from rfl]
  rw [show (unpack (base.val x)).centre = (base.val x).1 from rfl]
  cases found : (FaceWitness.pairs (cs.val x) (vs.val x)).find? (FaceWitness.accept (cs.val x) (base.val x).1) with
  | none => rfl
  | some cv =>
    change (moveC (compose base' fstC) (compose v fstC) sndC).val ((x,cv),t.val (x,cv)) = _
    rw [moveC_val]
    change pack (BoxTransport.move (unpack (base.val x)) cv.2 (t.val (x,cv))) = _
    rw [show t.val (x,cv) = _ from timeC_val (compose cs fstC) c (left base') v (x,cv)]
    rfl

def trimC (b : Code α BoxData) (cs : Code α (List Point)) : Code α BoxData :=
  pair (left b) (minQ (right b) (diskR (left b) cs))

theorem trimC_val (b : Code α BoxData) (cs : Code α (List Point)) (x : α) :
    (trimC b cs).val x = pack (BoxTransport.trim (unpack (b.val x)) (FaceRay.guards (cs.val x))) := by
  change (_,min _ ((diskR (left b) cs).val x)) = _
  rw [diskR_val]; rfl

def tripleBoxC (cs vs : Code α (List Point)) (a b c : Code α Point) : Code α BoxData :=
  let hub := hubC cs vs a b c
  let base := thenPair hub (pair sndC (sideR sndC (compose a fstC) (compose b fstC) (compose c fstC)))
  let dest := thenPair base (carryC (compose cs fstC) (compose vs fstC) sndC)
  thenPair dest (trimC sndC (compose cs fstC))

theorem tripleBoxC_val (cs vs : Code α (List Point)) (a b c : Code α Point) (x : α) :
    (tripleBoxC cs vs a b c).val x =
      pack (PolygonBox.fromTriple (cs.val x) (vs.val x) (a.val x) (b.val x) (c.val x)) := by
  let hub := hubC cs vs a b c
  let base := thenPair hub (pair sndC (sideR sndC (compose a fstC) (compose b fstC) (compose c fstC)))
  let dest := thenPair base (carryC (compose cs fstC) (compose vs fstC) sndC)
  change (trimC sndC (compose cs fstC)).val (x,dest.val x) = _
  rw [trimC_val]
  change pack (BoxTransport.trim (unpack (dest.val x)) (FaceRay.guards (cs.val x))) = _
  have carry : dest.val x = pack (PolygonBox.carry (cs.val x) (vs.val x) (unpack (base.val x))) :=
    carryC_val (compose cs fstC) (compose vs fstC) sndC (x,base.val x)
  rw [carry]
  have baseEq : base.val x = pack (makeBox (hub.val x) (FaceHub.sides (a.val x) (b.val x) (c.val x))) := by
    change (hub.val x,(sideR sndC (compose a fstC) (compose b fstC) (compose c fstC)).val (x,hub.val x)) = _
    rw [sideR_val]; rfl
  rw [baseEq,show hub.val x = _ from hubC_val cs vs a b c x]
  rfl

def boxCode : Code (List Point × List Point) BoxData :=
  optionC (triangleC sndC) (constC ((0,0),0))
    (tripleBoxC (left fstC) (right fstC) (left sndC) (left (right sndC)) (right (right sndC)))

theorem boxCode_val (cs vs : List Point) :
    boxCode.val (cs,vs) = pack (PolygonBox.build cs vs) := by
  simp only [boxCode,optionC,triangleC_val,PolygonBox.build]
  rw [show (sndC : Code (List Point × List Point) (List Point)).val (cs,vs) = vs from rfl]
  cases found : FaceSeed.triangle? vs with
  | none => rfl
  | some t => exact tripleBoxC_val _ _ _ _ _ ((cs,vs),t)

def build (cs vs : List Point) : Box × ℕ :=
  (unpack (boxCode.val (cs,vs)),boxCode.cost (cs,vs))

theorem build_value (cs vs : List Point) : (build cs vs).1 = PolygonBox.build cs vs :=
  congrArg unpack (boxCode_val cs vs)

def inputCap : P := .plus (.times (.k 2) (.times .var (.plus (.times (.k 2) (.plus .var (.k 1))) (.k 2)))) (.k 3)

theorem build_bound : ∃ A k : ℕ, ∀ (cs vs : List Point) (B : ℕ),
    (∀ p∈cs, pointBound p B) → (∀ p∈vs, pointBound p B) →
    (build cs vs).2 ≤ A*(1+cs.length+vs.length+B)^k := by
  obtain ⟨A,k,cap⟩ := (P.comp boxCode.cap inputCap).power
  refine ⟨A,k,?_⟩
  intro cs vs B hc hv
  let N := cs.length+vs.length+B
  have b : B≤N := by dsimp [N]; omega
  have pointSize {p : Point} (h : pointBound p B) : width p ≤ 2*(N+1)+1 := by
    have h1 := widthBound h.1; have h2 := widthBound h.2
    change width p.1+width p.2+1 ≤ _; omega
  have side (ps : List Point) (len : ps.length ≤ N) (hs : ∀ p∈ps, pointBound p B) :
      width ps ≤ N*(2*(N+1)+2)+1 := by
    exact (listWidth_bound _ _ (fun a ha => pointSize (hs a ha))).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  have s1 := side cs (by dsimp [N]; omega) hc
  have s2 := side vs (by dsimp [N]; omega) hv
  have inp : width (cs,vs) ≤ inputCap.atN N := by
    change width cs+width vs+1 ≤ 2*(N*(2*(N+1)+2))+3; omega
  have run := (boxCode.valid (cs,vs)).trans (boxCode.cap.monotone inp)
  change boxCode.cost (cs,vs) ≤ _
  have upper := cap N
  change boxCode.cap.atN (inputCap.atN N) ≤ A*(N+1)^k at upper
  rw [show 1+cs.length+vs.length+B=N+1 by dsimp [N]; omega]
  exact (Nat.le_add_left _ _).trans (run.trans upper)

end MostLikelyDelaunay.FaceCost
