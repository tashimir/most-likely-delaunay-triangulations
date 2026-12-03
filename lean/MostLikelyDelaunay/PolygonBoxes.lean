-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BoxNumbers

namespace MostLikelyDelaunay.PolygonBoxes
open GridCurves
open LayoutCode (Rep Op)
open BoxLists RationalMachine BoxNumbers
open BoxNumbers (maxHeightC minListC)
abbrev BoxData := Point × ℚ
variable {α : Type} [Rep α]

def pointsQ (p : Op α Point) : Op α (List ℚ) :=
  consC (left p) (singletonC (right p))

def radiusC (qs : Op α (List ℚ)) : Op α ℚ :=
  let h := compose maxHeightC qs
  let h2 := mul h h
  let h4 := mul h2 h2
  let h8 := mul h4 h4
  divQ (constC 1) (mul (constC 16) (mul h8 h2))

def sideData (a b c : Op α Point) : Op α (List ℚ) :=
  let edge (u v : Op α Point) := compose appendC (pair (pointsQ u) (pointsQ v))
  compose appendC (pair (edge a b) (compose appendC (pair (edge b c) (edge c a))))

def sideR (p a b c : Op α Point) : Op α ℚ :=
  radiusC (compose appendC (pair (pointsQ p) (sideData a b c)))

def diskData (cs : Op α (List Point)) : Op α (List ℚ) :=
  compose concatC (mapWith cs (consC (left sndC) (consC (right sndC) (singletonC (constC 1)))))

def diskR (p : Op α Point) (cs : Op α (List Point)) : Op α ℚ :=
  radiusC (compose appendC (pair (pointsQ p) (diskData cs)))

def orientC (a b c : Op α Point) : Op α ℚ :=
  sub (mul (sub (left b) (left a)) (sub (right c) (right a)))
      (mul (sub (right b) (right a)) (sub (left c) (left a)))

def sqC (x c : Op α Point) : Op α ℚ :=
  let dx := sub (left x) (left c)
  let dy := sub (right x) (right c)
  add (mul dx dx) (mul dy dy)

def gapC (c d x : Op α Point) := sub (sqC x d) (sqC x c)

def crossingC (c d h v : Op α Point) :=
  divQ (gapC c d h) (sub (gapC c d h) (gapC c d v))

def midC (a b : Op α Point) := pair
  (divQ (add (left a) (left b)) (constC 2)) (divQ (add (right a) (right b)) (constC 2))

def centroidC (a b c : Op α Point) := pair
  (divQ (add (add (left a) (left b)) (left c)) (constC 3))
  (divQ (add (add (right a) (right b)) (right c)) (constC 3))

def anchorsC (vs cs : Op α (List Point)) : Op α (List Point) :=
  compose appendC (pair vs (mapWith (allPairs cs cs) (midC (left sndC) (right sndC))))

def triangleC (vs : Op α (List Point)) : Op α (Option (Point × Point × Point)) :=
  findWith (allPairs vs (allPairs vs vs)) (ltQ (constC 0) (orientC (left sndC) (left (right sndC)) (right (right sndC))))

def firstC (cs : Op α (List Point)) (c h v : Op α Point) : Op α ℚ :=
  let c' := compose c fstC
  let h' := compose h fstC
  let v' := compose v fstC
  let d := sndC
  compose minListC (mapWith cs (ifC (ltQ (gapC c' d v') (constC 0)) (crossingC c' d h' v') (constC 1)))

def stepC (cs : Op α (List Point)) (h v : Op α Point) :=
  let diff := add (absQ (sub (left v) (left h))) (absQ (sub (right v) (right h)))
  minQ (constC (1/2)) (divQ (diskR v cs) (mul (constC 2) (add diff (constC 1))))

def timeC (cs : Op α (List Point)) (c h v : Op α Point) :=
  thenPair (firstC cs c h v) (ifC (ltQ sndC (constC 1)) sndC (sub (constC 1)
    (stepC (compose cs fstC) (compose h fstC) (compose v fstC))))

def acceptC (cs : Op α (List Point)) (h c v : Op α Point) : Op α Bool :=
  boolAnd (compose allC (mapWith cs (leQ (constC 0) (gapC (compose c fstC) sndC (compose h fstC)))))
    (ltQ (constC 1) (sqC v c))

def findPairC (cs vs : Op α (List Point)) (h : Op α Point) :=
  findWith (allPairs cs vs) (acceptC (compose cs fstC) (compose h fstC) (left sndC) (right sndC))

def hubC (cs vs : Op α (List Point)) (a b c : Op α Point) : Op α Point :=
  let cen := centroidC a b c
  compose selector (pair (anchorsC vs cs) (pair cen (sideR cen a b c)))

def moveC (base : Op α BoxData) (v : Op α Point) (t : Op α ℚ) : Op α BoxData :=
  let h := left base
  pair (pair (add (left h) (mul t (sub (left v) (left h))))
             (add (right h) (mul t (sub (right v) (right h)))))
       (mul (sub (constC 1) t) (right base))

def carryC (cs vs : Op α (List Point)) (base : Op α BoxData) : Op α BoxData :=
  let pair? := findPairC cs vs (left base)
  let base' := compose base fstC
  let v := right sndC
  let time := timeC (compose cs fstC) (left sndC) (left base') v
  optionC pair? base (thenPair time (moveC (compose base' fstC) (compose v fstC) sndC))

def trimC (b : Op α BoxData) (cs : Op α (List Point)) : Op α BoxData :=
  pair (left b) (minQ (right b) (diskR (left b) cs))

def tripleBoxC (cs vs : Op α (List Point)) (a b c : Op α Point) : Op α BoxData :=
  let hub := hubC cs vs a b c
  let base := thenPair hub (pair sndC (sideR sndC (compose a fstC) (compose b fstC) (compose c fstC)))
  let dest := thenPair base (carryC (compose cs fstC) (compose vs fstC) sndC)
  thenPair dest (trimC sndC (compose cs fstC))

def boxCode : Op (List Point × List Point) BoxData :=
  optionC (triangleC sndC) (constC ((0,0),0))
    (tripleBoxC (left fstC) (right fstC) (left sndC) (left (right sndC)) (right (right sndC)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem builds (cs vs : List Point) : boxCode.val (cs,vs)=FaceCost.pack (PolygonBox.build cs vs) := by
  apply Eq.trans _ (FaceCost.boxCode_val cs vs)
  rfl

end MostLikelyDelaunay.PolygonBoxes
