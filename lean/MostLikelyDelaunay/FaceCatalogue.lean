-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceBoxes
import MostLikelyDelaunay.RationalClearance

namespace MostLikelyDelaunay.FaceCatalogue

open GridCurves ProtectedCells RationalClearance

abbrev Circle := Point × ℚ

def toReal (d : Circle) : Center × ℝ := (realPoint d.1,d.2)

def circumcentre (a b c : Point) : Point :=
  let s := normSq b - normSq a
  let t := normSq c - normSq a
  let det := 2 * orient a b c
  ((s*(c.2-a.2)-t*(b.2-a.2))/det,((b.1-a.1)*t-(c.1-a.1)*s)/det)

def circle (a b c : Point) : Circle :=
  let o := circumcentre a b c
  (o,distSq o a)

private theorem solve (u v w z s t : ℚ) (h : u*z-v*w ≠ 0) :
    let X := (s*z-t*v)/(2*(u*z-v*w))
    let Y := (u*t-w*s)/(2*(u*z-v*w))
    2*X*u+2*Y*v=s ∧ 2*X*w+2*Y*z=t := by
  let D := 2*(u*z-v*w)
  have hd : D ≠ 0 := mul_ne_zero (by norm_num) h
  have hx := div_mul_cancel₀ (s*z-t*v) hd
  have hy := div_mul_cancel₀ (u*t-w*s) hd
  intro X Y
  change X*D = s*z-t*v at hx
  change Y*D = u*t-w*s at hy
  constructor <;> apply mul_right_cancel₀ hd
  · calc
      _ = 2*u*(X*D)+2*v*(Y*D) := by ring
      _ = s*D := by rw [hx,hy]; dsimp [D]; ring
  · calc
      _ = 2*w*(X*D)+2*z*(Y*D) := by ring
      _ = t*D := by rw [hx,hy]; dsimp [D]; ring

theorem through (a b c : Point) (noncol : orient a b c ≠ 0) :
    let d := circle a b c
    distSq d.1 a = d.2 ∧ distSq d.1 b = d.2 ∧ distSq d.1 c = d.2 := by
  let o := circumcentre a b c
  obtain ⟨h₁,h₂⟩ := solve (b.1-a.1) (b.2-a.2) (c.1-a.1) (c.2-a.2)
    (normSq b - normSq a) (normSq c - normSq a) noncol
  change 2*o.1*(b.1-a.1)+2*o.2*(b.2-a.2) = normSq b - normSq a at h₁
  change 2*o.1*(c.1-a.1)+2*o.2*(c.2-a.2) = normSq c - normSq a at h₂
  change distSq o a = distSq o a ∧ distSq o b = distSq o a ∧ distSq o c = distSq o a
  unfold normSq at h₁ h₂; unfold distSq
  exact ⟨rfl,by linarith only [h₁],by linarith only [h₂]⟩

theorem real_distance (x c : Point) : distanceSq x (realPoint c) = (distSq c x : ℝ) := by
  change ((x.1:ℝ)-(c.1:ℝ))^2+((x.2:ℝ)-(c.2:ℝ))^2 = (distSq c x : ℝ)
  simp [distSq]

theorem point_injective : Function.Injective realPoint := by
  intro a b eq
  have h₁ : (a.1:ℝ) = b.1 := congrArg Prod.fst eq
  have h₂ : (a.2:ℝ) = b.2 := congrArg Prod.snd eq
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem toReal_injective : Function.Injective toReal := by
  intro d e eq
  have radii : (d.2:ℝ) = e.2 := congrArg Prod.snd eq
  exact Prod.ext (point_injective (congrArg Prod.fst eq)) (by exact_mod_cast radii)

def onCircle (S : Finset Point) (d : Circle) : Finset Point :=
  S.filter (fun x => distSq d.1 x = d.2)

theorem real_sites (S : Finset Point) (d : Circle) :
    FaceBoxes.sites S (toReal d) = onCircle S d := by
  ext x; simp [FaceBoxes.sites,onCircle,toReal,real_distance]

def qualifies (S C : Finset Point) (d : Circle) : Prop :=
  (∀ x∈S, d.2 ≤ distSq d.1 x) ∧ 4 ≤ (onCircle S d).card ∧ ¬(d.1 ∈ C ∧ d.2 = 1)

instance (S C : Finset Point) (d : Circle) : Decidable (qualifies S C d) := by
  unfold qualifies; infer_instance

theorem qualifies_iff (S C : Finset Point) (d : Circle) :
    qualifies S C d ↔ FaceBoxes.Unwanted S (C.image realPoint) (toReal d) := by
  have member : realPoint d.1 ∈ C.image realPoint ↔ d.1 ∈ C := by
    refine ⟨?_,fun h => Finset.mem_image_of_mem _ h⟩
    intro h
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    rwa [←point_injective eq]
  have unit : (d.2:ℝ) = 1 ↔ d.2 = 1 := by exact_mod_cast Iff.rfl (a := d.2 = 1)
  rw [FaceBoxes.Unwanted,real_sites]
  simp only [EmptyDisk,FaceBoxes.kept,qualifies,toReal,real_distance,Rat.cast_le,member,unit]

private def triples (ps : List Point) : List Circle :=
  ps.flatMap fun a => ps.flatMap fun b =>
    (ps.filter (fun c => decide (orient a b c ≠ 0))).map (circle a b)

def catalogue (ps cs : List Point) : List Circle :=
  (triples ps).dedup.filter (fun d => decide (qualifies ps.toFinset cs.toFinset d))

theorem nodup (ps cs : List Point) : (catalogue ps cs).Nodup :=
  (List.nodup_dedup _).filter _

private theorem enumerated {ps : List Point} {a b c : Point} (ha : a∈ps) (hb : b∈ps)
    (hc : c∈ps) (noncol : orient a b c ≠ 0) : circle a b c ∈ triples ps := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,?_,rfl⟩⟩⟩
  exact List.mem_filter.mpr ⟨hc,decide_eq_true noncol⟩

theorem real_iff (ps cs : List Point) (d : Center × ℝ) :
    FaceBoxes.Unwanted ps.toFinset (cs.toFinset.image realPoint) d ↔
      ∃ q ∈ catalogue ps cs, toReal q = d := by
  constructor
  · intro target
    have four := target.2.1
    obtain ⟨W,sub,sz⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (FaceBoxes.sites ps.toFinset d).card by omega)
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp sz
    have fromSite (p) (hp : p ∈ ({a,b,c}:Finset Point)) : p ∈ ps ∧ distanceSq p d.1 = d.2 := by
      obtain ⟨hs,on⟩ := Finset.mem_filter.mp (sub hp)
      exact ⟨List.mem_toFinset.mp hs,on⟩
    obtain ⟨am,ah⟩ := fromSite a (by simp)
    obtain ⟨bm,bh⟩ := fromSite b (by simp)
    obtain ⟨cm,ch⟩ := fromSite c (by simp)
    have noncol := distinct_on_circle ah bh ch ab ac bc
    let q := circle a b c
    obtain ⟨ha,hb,hc⟩ := through a b c noncol
    have lift (p : Point) (h : distSq q.1 p = q.2) : distanceSq p (toReal q).1 = (toReal q).2 := by
      change distanceSq p (realPoint q.1) = (q.2:ℝ)
      rw [real_distance,h]
    obtain ⟨centres,radii⟩ := FaceSites.same_circle ab ac bc (lift a ha) (lift b hb)
      (lift c hc) ah bh ch
    have eq : toReal q = d := Prod.ext centres radii
    have valid := (qualifies_iff ps.toFinset cs.toFinset q).mpr (eq ▸ target)
    exact ⟨q,List.mem_filter.mpr ⟨List.mem_dedup.mpr (enumerated am bm cm noncol),decide_eq_true valid⟩,eq⟩
  · rintro ⟨q,hq,rfl⟩
    exact (qualifies_iff _ _ q).mp (of_decide_eq_true (List.mem_filter.mp hq).2)

theorem mem_iff (ps cs : List Point) (q : Circle) :
    q ∈ catalogue ps cs ↔ qualifies ps.toFinset cs.toFinset q := by
  constructor
  · intro h; exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    obtain ⟨p,hp,eq⟩ := (real_iff ps cs (toReal q)).mp ((qualifies_iff _ _ q).mp h)
    rwa [← toReal_injective eq]

theorem length_bound (ps cs : List Point) :
    (catalogue ps cs).length ≤ ps.toFinset.card.choose 3 := by
  classical
  let outs := (catalogue ps cs).toFinset
  let I := {d // FaceBoxes.Unwanted ps.toFinset (cs.toFinset.image realPoint) d}
  let f (q : {q // q ∈ outs}) : I := ⟨toReal q.val,
    (real_iff ps cs _).mpr ⟨q.val,List.mem_toFinset.mp q.property,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (toReal_injective (congrArg Subtype.val h))
  obtain ⟨g,ig⟩ := FaceBoxes.triple_index ps.toFinset (cs.toFinset.image realPoint)
  have cap := Fintype.card_le_of_injective (g ∘ f) (ig.comp inj)
  have size : outs.card ≤ ps.toFinset.card.choose 3 := by
    simpa only [Fintype.card_coe,Finset.card_powersetCard] using cap
  simpa only [outs,List.toFinset_card_of_nodup (nodup ps cs)] using size

end MostLikelyDelaunay.FaceCatalogue
