-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteTranslate
import MostLikelyDelaunay.BinaryDivision
import MostLikelyDelaunay.PackedMax

namespace MostLikelyDelaunay.SiteRadius
open LayoutCode LayoutLists BinaryOps SiteFractions WordMachine
open BinaryDivision (quotient difference)

private theorem ceil_ratio (n d : ℕ) (hd:0<d) :
    ⌈(n:ℚ)/d⌉₊=(n+(d-1))/d := by
  apply eq_of_forall_ge_iff
  intro z
  rw [Nat.ceil_le,div_le_iff₀ (by exact_mod_cast hd : 0<(d:ℚ)),←Nat.cast_mul]
  rw [Nat.cast_le,←Nat.lt_succ_iff (m:=(n+(d-1))/d),Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

def absN : Op Signed N := branch ((fst.pair snd).comp leOp) ((snd.pair fst).comp difference)
  ((fst.pair snd).comp difference)

theorem absolute (x : Signed) :
    ((absN.val x).n:ℚ)=|((x.1.n:ℚ)-x.2.n)| := by
  by_cases eq:x.1.n≤x.2.n
  · have c:(x.1.n:ℚ)≤x.2.n:=by exact_mod_cast eq
    change ((if decide (x.1.n≤x.2.n) then N.mk (x.2.n-x.1.n) else N.mk (x.1.n-x.2.n)).n:ℚ)=_
    simp [eq,Nat.cast_sub,abs_of_nonpos (sub_nonpos.mpr c)]
  · have h:x.2.n≤x.1.n:=by omega
    have c:(x.2.n:ℚ)≤x.1.n:=by exact_mod_cast h
    change ((if decide (x.1.n≤x.2.n) then N.mk (x.2.n-x.1.n) else N.mk (x.1.n-x.2.n)).n:ℚ)=_
    simp [eq,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr c)]

def ceiling : Op Frac N :=
  let n:=fst.comp absN
  let dm:=(snd.pair (konst (N.mk 1))).comp difference
  ((anum n dm).pair snd).comp quotient

theorem ceiling_value (f : Frac) (ok:proper f) : (ceiling.val f).n=⌈|val f|⌉₊ := by
  rw [val,abs_div,←absolute f.1,abs_of_nonneg (by positivity : (0:ℚ)≤f.2.n),ceil_ratio _ _ (Nat.pos_of_ne_zero ok)]
  rfl

private def table : Op (List N) (List (ℕ×(N×N))) := OpMap ((konst (0:ℕ)).pair (var.pair (konst (N.mk 0))))
private def mx (xs:List N) := xs.foldr (fun x m=>max x.n m) 0
private def ys (xs:List N) : GridComponentSeparation.Table:=xs.map fun x=>(0,x.n,0)
private theorem bank (xs : List N) : enc (table.val xs)=PackedBase.table (ys xs) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change CompilePair.pairWord _ (enc (table.val xs)) =
      CompilePair.pairWord _ (PackedBase.table (ys xs))
    rw [ih];rfl
private theorem maxes (xs : List N) : PackedBase.mx (ys xs)=mx xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change PackedBase.mx ((0,(x.n,0))::ys xs)=max x.n (mx xs)
    rw [PackedBase.mx_cons,ih]

def maximum : Op (List N) N where
  val xs:=⟨mx xs⟩
  tm:=Fold.thenDo table.tm PackedMax.machine
  run xs:=by
    rw [Fold.thenDo,Compose.exact_result,table.run,bank,PackedMax.exact_max,maxes]
    rfl

private def flat (left : Bool) : Op (List SiteTranslate.Row) (List XY) :=
  ((konst (0:ℕ)).pair var).comp ((if left then snd.R.L else snd.R.R).flatE)
def radius : Op (List SiteTranslate.Row) N :=
  (((flat true).pair (flat false)).comp app).comp ((OpMap (fst.comp ceiling)).comp maximum)

theorem exact (rs : List SiteTranslate.Row) (ok:∀ r∈rs,SiteTranslate.properRow r) :
    ((radius.val rs).n:ℚ)=CellsTranslate.radiusCode.val (rs.map SiteTranslate.read) := by
  let ps:=rs.flatMap (fun r=>r.2.1)++rs.flatMap (fun r=>r.2.2)
  have valid (p:XY) (hp:p∈ps) : good p:=by
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨r,h,hp⟩:=List.mem_flatMap.mp hp;exact (ok r h).1 _ hp
    · obtain ⟨r,h,hp⟩:=List.mem_flatMap.mp hp;exact (ok r h).2 _ hp
  have same : CellsTranslate.allData.val (rs.map SiteTranslate.read)=ps.map xy := by
    change ((rs.map SiteTranslate.read).map (fun r=>r.2.1)).flatten++
      ((rs.map SiteTranslate.read).map (fun r=>r.2.2)).flatten=_
    simp [ps,SiteTranslate.read,List.map_append,List.flatMap_def,Function.comp_def]
  change (↑(mx (ps.map (fun p=>(ceiling.val p.1)))):ℚ)=
    ↑(CellsTranslate.radiusNat (CellsTranslate.allData.val (rs.map SiteTranslate.read)))
  rw [same]
  apply congrArg Nat.cast
  generalize ps=points at valid ⊢
  induction points with
  | nil=>rfl
  | cons x xs ih=>
    change max (ceiling.val x.1).n _=max ⌈|(xy x).1|⌉₊ _
    rw [ceiling_value x.1 (valid x (by simp)).1]; congr 1
    exact ih (fun p hp=>valid p (by simp [hp]))

def separated : Op (List SiteTranslate.Row) (List XY × List XY) :=
  (radius.pair var).comp SiteTranslate.both

end MostLikelyDelaunay.SiteRadius
