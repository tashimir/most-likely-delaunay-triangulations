-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellPlace
import MostLikelyDelaunay.BinaryDivision
import MostLikelyDelaunay.StabilityJitterBits

namespace MostLikelyDelaunay.CellJitter
open LayoutCode LayoutLists SiteFractions BinaryOps
open CellPlace

def reciprocal : Op Frac Frac := (snd.pair (konst (N.mk 0))).pair (fst.comp BinaryDivision.difference)

theorem reciprocates (f : Frac) (h : proper f) (pos : 0<val f) :
    proper (reciprocal.val f) ∧ val (reciprocal.val f)=1/val f := by
  have hd:(0:ℚ)<f.2.n:=by exact_mod_cast Nat.pos_of_ne_zero h
  have hn : (0:ℚ)<(f.1.1.n:ℚ)-f.1.2.n:= (div_pos_iff_of_pos_right hd).mp pos
  have less : f.1.2.n < f.1.1.n :=by exact_mod_cast (sub_pos.mp hn)
  constructor
  · change f.1.1.n - f.1.2.n ≠ 0;omega
  · change ((f.2.n:ℚ)-0) / ((f.1.1.n-f.1.2.n:ℕ):ℚ)=1/(((f.1.1.n:ℚ)-f.1.2.n)/f.2.n)
    rw [sub_zero,Nat.cast_sub less.le,one_div,inv_div]

abbrev Data := List XY×(Frac×Frac)
private def unit32 : Frac := ((⟨1⟩,⟨0⟩),⟨32⟩)
def radius : Op (Frac×Frac) Frac := mulF native (mulF native fst snd) (konst unit32)
theorem radius_ok (s t : Frac) (hs : proper s) (ht : proper t) :
    proper (radius.val (s,t)) ∧ val (radius.val (s,t))=val s*val t/32 := by
  refine ⟨(mul_ok ..).2 ⟨(mul_ok ..).2 ⟨hs,ht⟩,(by norm_num [proper,unit32]:proper unit32)⟩,?_⟩
  rw [radius,mul_val,mul_val]
  change val s*val t*val unit32=_
  norm_num [val,unit32,div_eq_mul_inv]

private def rescale : Op (Frac×XY) XY := (mulF native snd.L fst).pair (mulF native snd.R fst)

def sites : Op Data (List XY) :=
  let placed:=((snd.comp radius).pair fst).comp place
  ((snd.L.comp reciprocal).pair placed).comp rescale.mapE

theorem computed (ps : List XY) (s t : Frac) (hp : ∀ p∈ps,good p) (hs : proper s) (ht : proper t)
    (spos : 0<val s) (tpos : 0<val t) :
    let ys:=sites.val (ps,s,t)
    (∀ y∈ys,good y) ∧ ys.map xy=GenericCentres.centres (val s) (val t) (ps.map xy) := by
  let r:=radius.val (s,t)
  obtain ⟨hr,er⟩:=radius_ok s t hs ht
  have pos:0<val r:=by rw [show val r=val s*val t/32 from er];positivity
  obtain ⟨h,eq⟩:=exact_placement ps r hr pos hp
  let qs:=place.val (r,ps)
  have hi:=reciprocates s hs spos
  let scale:=fun q:XY=>rescale.val (reciprocal.val s,q)
  have read (q:XY) : xy (scale q)=GenericCentres.rescale (val s) (xy q) := by
    apply Prod.ext
    all_goals change val ((mulF native _ _).val (reciprocal.val s,q))=_
              rw [mul_val]
    all_goals change _ * val (reciprocal.val s)=_ / _
              simp only [hi.2,div_eq_mul_inv,one_mul]; rfl
  change (∀ p ∈ qs.map scale,good p) ∧ (qs.map scale).map xy=_
  constructor
  · intro p mem;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp mem
    exact ⟨(mul_ok ..).2 ⟨(h q hq).1,hi.1⟩,(mul_ok ..).2 ⟨(h q hq).2,hi.1⟩⟩
  · rw [List.map_map]
    change qs.map (fun a=>xy (scale a))=_
    simp only [read]
    change qs.map (GenericCentres.rescale (val s) ∘ xy) = _
    rw [←List.map_map]
    rw [show qs.map xy=_ from eq,show val r=_ from er]
    rfl

end MostLikelyDelaunay.CellJitter
