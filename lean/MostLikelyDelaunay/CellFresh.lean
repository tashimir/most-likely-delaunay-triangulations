-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.CellPredicates
import MostLikelyDelaunay.CandidateLists

namespace MostLikelyDelaunay.CellFresh
open LayoutCode LayoutLists CellPredicates SiteFractions
open RationalGridInsertion GridCurves

variable {α β : Type} [Rep α] [Rep β]

def allOn (xs : Op α (List β)) (b : Op (α×β) Bool) : Op α Bool :=
  let flags:=(var.pair xs).comp b.mapE
  let fails:=((konst false).pair flags).comp (CandidateLists.has CandidateLists.boolInject)
  choose fails (konst false) (konst true)

theorem allOn_iff (xs : Op α (List β)) (b : Op (α×β) Bool) (ctx : α) :
    (allOn xs b).val ctx=true ↔ ∀ x∈xs.val ctx,b.val (ctx,x)=true := by
  change (if (CandidateLists.has _).val (false,(xs.val ctx).map (fun x=>b.val (ctx,x))) then false else true)=true ↔ _
  rw [CandidateLists.has_val];simp

def notOp (x : Op α Bool) := choose x (konst false) (konst true)
def andOp (x y : Op α Bool) := choose x y (konst false)

theorem notOp_iff (x : Op α Bool) (a : α) : (notOp x).val a=true ↔ ¬x.val a=true := by
  change (if x.val a then false else true)=true ↔ _;cases x.val a <;> decide

theorem andOp_iff (x y : Op α Bool) (a : α) : (andOp x y).val a=true ↔ x.val a=true ∧ y.val a=true := by
  change (if x.val a then y.val a else false)=true ↔ _;cases x.val a <;> simp

def same : Op (XY×XY) Bool := andOp (eqF native fst.L snd.L) (eqF native fst.R snd.R)

theorem same_iff {x a : XY} (hx : good x) (ha : good a) : same.val (x,a)=true ↔ xy x=xy a := by
  rw [same,andOp_iff,eq_val _ _ _ _ hx.1 ha.1,eq_val _ _ _ _ hx.2 ha.2]
  simp [xy,Prod.ext_iff,Op.comp,fst,snd]

abbrev Ctx := List XY×XY
abbrev A := Ctx×XY
abbrev B := A×XY
abbrev C := B×XY

def different : Op A Bool := notOp ((fst.R.pair snd).comp same)

def line : Op B Bool :=
  let eq:=(fst.R.pair snd).comp same
  let q:=fst.R.pair (snd.pair (fst.L.R.pair fst.L.R))
  choose eq (konst true) (notOp (q.comp (zero (area .first .second .last))))

private theorem line_ok (xs : List XY) (x a b : XY) (hx : good x) (ha : good a) (hb : good b) :
    line.val (((xs,x),a),b)=true ↔ (xy a≠xy b → orient (xy a) (xy b) (xy x)≠0) := by
  let q:Quad:=(a,b,x,x)
  have hv:Valid q:=⟨ha,hb,hx,hx⟩
  change (if same.val (a,b) then true else (if (zero _).val q then false else true))=true ↔ _
  rw [area_zero _ _ _ q hv]
  change (if same.val (a,b) then true else if decide (orient (xy a) (xy b) (xy x)=0) then false else true)=true ↔ _
  by_cases e:same.val (a,b)=true <;> simp_all [same_iff ha hb]

def circ : Op C Bool :=
  let q:=fst.L.R.pair (fst.R.pair (snd.pair fst.L.L.R))
  choose (q.comp (zero (area .first .second .third))) (konst true) (notOp (q.comp (zero circle)))

private theorem circ_ok (xs : List XY) (x a b c : XY) (hx : good x) (ha : good a) (hb : good b) (hc : good c) :
    circ.val ((((xs,x),a),b),c)=true ↔
      (orient (xy a) (xy b) (xy c)≠0 → incircle (xy a) (xy b) (xy c) (xy x)≠0) := by
  let q:Quad:=(a,b,c,x)
  have hv:Valid q:=⟨ha,hb,hc,hx⟩
  change (if (zero (area .first .second .third)).val q then true else (if (zero circle).val q then false else true))=true ↔ _
  rw [area_zero _ _ _ q hv,circle_zero a b c x hv]
  change (if decide (orient (xy a) (xy b) (xy c)=0) then true else if decide (incircle _ _ _ _=0) then false else true)=true ↔ _
  by_cases h:orient (xy a) (xy b) (xy c)=0 <;> simp [h]

def fresh : Op Ctx Bool :=
  andOp (allOn fst different) (andOp (allOn fst (allOn fst.L line)) (allOn fst (allOn fst.L (allOn fst.L.L circ))))

theorem fresh_ok (xs : List XY) (x : XY) (hx : good x) (hs : ∀ a∈xs,good a) :
    fresh.val (xs,x)=true ↔ Fresh (xs.map xy).toFinset (xy x) := by
  rw [fresh,andOp_iff,andOp_iff,allOn_iff,allOn_iff,allOn_iff]
  simp only [allOn_iff,different,notOp_iff]
  change ((∀ a∈xs,¬same.val (x,a)=true) ∧ (∀ a∈xs,∀ b∈xs,line.val (((xs,x),a),b)=true) ∧
    ∀ a∈xs,∀ b∈xs,∀ c∈xs,circ.val ((((xs,x),a),b),c)=true) ↔ _
  have dif (a) (h:a∈xs) := same_iff hx (hs a h)
  have lines (a) (h:a∈xs) (b) (j:b∈xs) := line_ok xs x a b hx (hs a h) (hs b j)
  have circles (a) (h:a∈xs) (b) (j:b∈xs) (c) (k:c∈xs) := circ_ok xs x a b c hx (hs a h) (hs b j) (hs c k)
  simp +contextual only [dif,lines,circles,Fresh,List.mem_toFinset,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂]
  grind

end MostLikelyDelaunay.CellFresh
