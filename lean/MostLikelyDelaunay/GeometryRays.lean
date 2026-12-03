-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityContacts
import MostLikelyDelaunay.GeometryLinear
import MostLikelyDelaunay.GeometryAssembly

set_option maxHeartbeats 3200000
namespace MostLikelyDelaunay.GeometryRays

open OrthogonalVisibility Probability GeometryLabels CellRealization IncirclePolynomial CycleRecords

def slot {D : Bars n m} (H : GridCellContactModel.Contacts D) : Cells D→Fin 4→Slots D
  | .inl q => ![.inl (.inl q),.inl (.inl ⟨q.1,pred q.2⟩),.inl (.inr q),.inr (.inl q)]
  | .inr e => ![.inr (.inr (.inl e)),.inl (.inr (onEdge D H e .lower)),
    .inl (.inr (onEdge D H e .upper)),.inr (.inr (.inr e))]

def reversed {D : Bars n m} (a : Cells D) (i : Fin 4) : Bool :=
  match a with | .inl _ => i=1 | .inr _ => i=1 ∨ i=2

theorem point_eq (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (a : Cells D) (i : Fin 4) :
    point D t u (slot H a i)=site (actualCell D t u a) i := by
  cases a with
  | inl q =>
    fin_cases i
    · rfl
    · exact cycle_shared D H t q.2
    · rfl
    · rfl
  | inr e =>
    fin_cases i
    · rfl
    · exact bridge_shared D H t u e .lower
    · exact bridge_shared D H t u e .upper
    · rfl

noncomputable def ray (c : Cell) (i : Fin 4) : ℂ :=
  let p:=site c i; let o:=centre c.pos
  ⟨(p.1:ℝ)-o.1,(p.2:ℝ)-o.2⟩

private theorem opposite_ray (c d : Cell) (i j : Fin 4) (ne : c.pos≠d.pos) (hit : site c i=site d j) :
    ray c i= -ray d j := by
  let x:=site c i
  have h1 : VoronoiSegment.sq x (centre c.pos)=1 := vertices_unit c (List.getElem_mem ..)
  have h2 : VoronoiSegment.sq x (centre d.pos)=1 := by rw [show x=_ from hit];exact vertices_unit d (List.getElem_mem ..)
  obtain ⟨k,eq,loc,_⟩:=contact ne h2 h1.le
  change (⟨(x.1:ℝ)-(centre c.pos).1,(x.2:ℝ)-(centre c.pos).2⟩:ℂ) = -ray d j
  dsimp only [ray];rw [←hit,←show x=site c i from rfl,eq,loc]
  cases k <;> apply Complex.ext <;> simp [next,shift,unit,centre] <;> ring

theorem direction (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (a : Cells D) (i : Fin 4) :
    ray (actualCell D t u a) i=
      if reversed a i then -directionAt D t u (slot H a i) else directionAt D t u (slot H a i) := by
  have anti (p : Cells D) (k : Fin 4) (sw : reversed p k=true) (ne : p≠(owner D (slot H p k)).1) :
      ray (actualCell D t u p) k=(if reversed p k then -directionAt D t u (slot H p k) else directionAt D t u (slot H p k)) := by
    simp only [sw,ite_true]
    exact opposite_ray _ _ _ _ (fun eq => ne (positions_injective D H eq)) (point_eq D H t u p k).symm
  cases a with
  | inl q =>
    fin_cases i <;> first | rfl | skip
    apply anti _ _ rfl
    intro e
    have j : q=⟨q.1,pred q.2⟩:=Sum.inl.inj e
    have jj : q.2=pred q.2 := by cases q;simpa using j
    exact pred_ne (by have:=row_count D H q.1;omega) q.2 jj.symm
  | inr e => fin_cases i <;> first | rfl | exact anti _ _ rfl (by simp [slot,owner])

theorem shifted (r : ℕ) (b : Fin k) (c : Cell) (i : Fin 4) :
    ray (GeometryAssembly.moveCell r b c) i=ray c i := by
  have siteEq : site (GeometryAssembly.moveCell r b c) i=Separate.shift r b (site c i) := by
    simp only [site,GeometryAssembly.sites,List.getElem_map]
  dsimp only [ray]; rw [siteEq,GeometryAssembly.cen]
  apply Complex.ext <;> simp [Separate.shift]

theorem with_noise (c : Cell) (i : Fin 4) (z : ℂ) :
    dot (GeometryArea.reference c i)
      (GeometryArea.rotateReal (GeometryLinear.back c.dir) (z.re,z.im)) =
    inner ℝ (ray c i) z := by
  have h:= GeometryArea.local_eq c i
  have real := congrArg Prod.fst h
  have imag := congrArg Prod.snd h
  have oi : GridCurves.realPoint (centre c.pos)=LatticePacking.centre c.pos := by
    ext <;> simp [GridCurves.realPoint,centre,LatticePacking.centre]
  change (GridCurves.realPoint (site c i)).1-(LatticePacking.centre c.pos).1=_ at real
  change (GridCurves.realPoint (site c i)).2-(LatticePacking.centre c.pos).2=_ at imag
  rw [←oi] at real imag
  change _ = (z * star (ray c i)).re
  rw [Complex.mul_re];simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  cases dir : c.dir <;> simp only [GeometryLinear.back,GeometryArea.rotateReal,dir] at * <;>
    simp only [ray] <;> dsimp only [GridCurves.realPoint] at real imag <;>
    dsimp only [dot] <;> rw [real,imag] <;> ring

end MostLikelyDelaunay.GeometryRays
