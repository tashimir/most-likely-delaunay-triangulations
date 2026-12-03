-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CatalogueLists
import MostLikelyDelaunay.RationalCompletion
import MostLikelyDelaunay.FaceCostRational
import MostLikelyDelaunay.FaceCostLists

namespace MostLikelyDelaunay.CatalogueCost

open GridCurves FaceCatalogue FaceCost FaceCost.Code CatalogueLists

variable {α : Type} [Width α]

private def negB (f : Code α Bool) : Code α Bool := ifC f (constC false) (constC true)

private def sameP (a b : Code α Point) : Code α Bool :=
  boolAnd (eqQ (left a) (left b)) (eqQ (right a) (right b))

private theorem same_ok (a b : Code α Point) (x : α) :
    (sameP a b).val x = decide (a.val x=b.val x) := by
  change (decide ((a.val x).1=(b.val x).1) && decide ((a.val x).2=(b.val x).2)) = _
  simp [Prod.ext_iff]

private def sameD (a b : Code α Circle) : Code α Bool :=
  boolAnd (sameP (left a) (left b)) (eqQ (right a) (right b))

private theorem sameD_ok (a b : Code α Circle) (x : α) :
    (sameD a b).val x = decide (a.val x=b.val x) := by
  change ((sameP _ _).val x && decide ((a.val x).2=(b.val x).2)) = _
  rw [same_ok]; simp [left,compose,fstC,Prod.ext_iff]

private def sqr (x : Code α ℚ) := mul x x

private def norm (a : Code α Point) := add (sqr (left a)) (sqr (right a))

def dist (o a : Code α Point) := add (sqr (sub (left a) (left o))) (sqr (sub (right a) (right o)))

private def orientC (a b c : Code α Point) :=
  sub (mul (sub (left b) (left a)) (sub (right c) (right a)))
    (mul (sub (right b) (right a)) (sub (left c) (left a)))

private def disk (a b c : Code α Point) : Code α Circle :=
  let s := sub (norm b) (norm a)
  let t := sub (norm c) (norm a)
  let det := mul (constC 2) (orientC a b c)
  let ox := divQ (sub (mul s (sub (right c) (right a))) (mul t (sub (right b) (right a)))) det
  let oy := divQ (sub (mul (sub (left b) (left a)) t) (mul (sub (left c) (left a)) s)) det
  let o := pair ox oy
  pair o (dist o a)

private theorem disk_ok (a b c : Code α Point) (x : α) :
    (disk a b c).val x = circle (a.val x) (b.val x) (c.val x) := by
  simp only [circle,circumcentre,normSq,orient,RationalClearance.distSq,pow_two]
  rfl

private abbrev Row := (List Point × Point) × Point

private def row : Code Row (List Circle) :=
  let xs := left (fstC : Code Row (List Point × Point))
  let a : Code (Row × Point) Point := right (left fstC)
  let b : Code (Row × Point) Point := right fstC
  let good := negB (eqQ (orientC a b sndC) (constC 0))
  mapWith (filterWith xs good) (disk a b sndC)

private theorem row_ok (ps : List Point) (a b : Point) : row.val ((ps,a),b) =
    (ps.filter (fun c => decide (orient a b c ≠ 0))).map (circle a b) := by
  unfold row
  change ((filterWith _ _).val _).map _ = _
  rw [filter_val]
  apply congrArg₂ (fun (l : List Point) (f : Point → Circle) => l.map f)
  · apply List.filter_congr
    intro x _
    change (if decide (orient a b x = 0) then false else true) = _
    by_cases h : orient a b x=0 <;> simp [h]
  · funext x; exact disk_ok _ _ _ _

private def triplesC : Code (List Point) (List Circle) :=
  flatWith idC (flatWith fstC row)

private theorem triples_ok (ps : List Point) : triplesC.val ps =
    ps.flatMap (fun a => ps.flatMap (fun b =>
      (ps.filter (fun c => decide (orient a b c ≠ 0))).map (circle a b))) := by
  change ((ps.map fun a => (ps.map fun b => row.val ((ps,a),b)).flatten)).flatten = _
  simp only [row_ok,List.flatMap_def]

private def fourC {β : Type} [Width β] : Code (List β) Bool :=
  ⟨fun xs => decide (4≤xs.length),fun xs => 5*(width xs+1),.times (.k 6) (.plus .var (.k 1)),
    fun xs => by change 1+5*(width xs+1) ≤ 6*(width xs+1); omega⟩

private def allWith {β : Type} [Width β] (xs : Code α (List β)) (test : Code (α × β) Bool) :=
  compose allC (mapWith xs test)

private theorem all_ok {β : Type} [Width β] (xs : Code α (List β)) (test : Code (α × β) Bool) (x : α) :
    (allWith xs test).val x = true ↔ ∀ y∈xs.val x, test.val (x,y)=true := by
  change ((xs.val x).map (fun y => test.val (x,y))).all id = true ↔ _
  simp

private abbrev Input := List Point × List Point
private abbrev Env := Input × Circle

def verticesC (xs : Code α (List Point)) (d : Code α Circle) : Code α (List Point) :=
  let e := compose d fstC
  filterWith xs (eqQ (dist (left e) sndC) (right e))

theorem vertices_ok (xs : Code α (List Point)) (d : Code α Circle) (x : α) :
    (verticesC xs d).val x = RationalCompletion.vertices (xs.val x) (d.val x) := by
  unfold verticesC; rw [filter_val]
  simp only [RationalCompletion.vertices,VoronoiSegment.sq,pow_two]; rfl

def dedupSites : Code (List Point) (List Point) := dedupC (sameP fstC sndC) (fun p q => same_ok _ _ (p,q))

theorem dedup_sites (ps : List Point) : dedupSites.val ps = ps.dedup := dedup_val ..

private def oldSites : Code Env (List Point) := left fstC
private def centres : Code Env (List Point) := right fstC
private def target : Code Env Circle := sndC
private def current : Code (Env × Point) Circle := right fstC
private def outsideC := allWith oldSites (leQ (right current) (dist (left current) sndC))
private def enoughC := compose fourC (compose dedupSites (verticesC oldSites target))
private def awayC := allWith centres (negB (sameP (left current) sndC))

private def qualifiesC : Code Env Bool :=
  boolAnd outsideC (boolAnd enoughC (negB (boolAnd (eqQ (right target) (constC 1)) (negB awayC))))

private theorem qualifies_ok (ps cs : List Point) (d : Circle) :
    qualifiesC.val ((ps,cs),d) = decide (qualifies ps.toFinset cs.toFinset d) := by
  let x := ((ps,cs),d)
  have out : outsideC.val x = true ↔ ∀ p∈ps, d.2 ≤ RationalClearance.distSq d.1 p := by
    unfold outsideC; rw [all_ok]
    change (∀ p∈ps, decide (d.2 ≤ _) = true) ↔ _
    simp only [decide_eq_true_eq,RationalClearance.distSq,pow_two]; rfl
  have four : enoughC.val x = true ↔ 4 ≤ (onCircle ps.toFinset d).card := by
    change decide (4 ≤ (dedupSites.val ((verticesC oldSites target).val x)).length) = true ↔ _
    rw [vertices_ok,dedup_sites,← List.card_toFinset]
    change decide (4 ≤ (RationalCompletion.vertices ps d).toFinset.card) = true ↔ _
    rw [RationalCompletion.vertices_spec,decide_eq_true_eq]
  have away : awayC.val x = true ↔ d.1 ∉ cs := by
    unfold awayC; rw [all_ok]
    change (∀ p∈cs, (if (sameP (left current) sndC).val (x,p) then false else true)=true) ↔ _
    simp only [same_ok]
    change (∀ p∈cs, (if decide (d.1=p) then false else true)=true) ↔ _
    constructor
    · intro h hm; simpa using h d.1 hm
    · intro h y hy; by_cases he : d.1=y
      · exact False.elim (h (he.symm ▸ hy))
      · simp [he]
  apply Bool.eq_iff_iff.mpr
  change (outsideC.val x && (enoughC.val x && (if
    (decide (d.2=1) && (if awayC.val x then false else true)) then false else true))) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,qualifies,List.mem_toFinset,out,four]
  by_cases hc : d.1∈cs
  · have no : awayC.val x=false := Bool.eq_false_iff.mpr (fun h => (away.mp h) hc)
    simp [no,hc]
  · have yes := away.mpr hc
    simp [yes,hc]

private def uniqueDisks : Code (List Circle) (List Circle) :=
  dedupC (sameD fstC sndC) (fun a b => sameD_ok _ _ (a,b))

def enumerate : Code Input (List Circle) :=
  filterWith (compose uniqueDisks (compose triplesC fstC)) qualifiesC

theorem catalogue_val (ps cs : List Point) : enumerate.val (ps,cs) = catalogue ps cs := by
  unfold enumerate; rw [filter_val]
  change (uniqueDisks.val (triplesC.val ps)).filter _ = _
  rw [show uniqueDisks.val (triplesC.val ps) = (triplesC.val ps).dedup from dedup_val ..,triples_ok]
  change List.filter _ _ = List.filter _ _
  apply List.filter_congr
  intro d _
  exact qualifies_ok ps cs d

end MostLikelyDelaunay.CatalogueCost
