-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CellCandidates
import MostLikelyDelaunay.CellFresh

namespace MostLikelyDelaunay.CellSelect
open SiteFractions LayoutCode LayoutLists LayoutIndex
open CellCandidates CellFresh
open CandidateLists (single)

abbrev Input := List XY×XY×Frac

def choices : Op Input (List XY) :=
  let k:=fst.comp (length.comp width)
  (snd.L.pair (snd.R.pair k)).comp candidates

private def keep : Op (List XY×XY) (List XY) := choose fresh (snd.comp single) (konst [])

def accepted : Op Input (List XY) := (fst.pair choices).comp keep.flatE

def select : Op Input XY :=
  let xs:=accepted
  let defaultValue:=(snd.L.comp single)
  ((xs.pair defaultValue).comp app).comp (hd (whole 0 0,whole 0 0))

private theorem readFirst {α β : Type} (f : α→β) (b : α→Bool) (c : β→Bool) (xs : List α) (d d' : α)
    (same : ∀ x∈xs,b x=c (f x)) :
    f ((xs.flatMap (fun x=>if b x then [x] else []) ++ [d]).headD d') =
      ((xs.map f).find? c).getD (f d) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have ha:=same a (by simp)
    have tail:=ih (fun z h=>same z (by simp [h]))
    cases h:b a with
    | false=>simpa [List.flatMap_cons,h,←ha] using tail
    | true=>simp [List.flatMap_cons,h,←ha]

theorem choose_mem (xs : List XY) (x : XY) (d : Frac) :
    select.val (xs,x,d)=x ∨ select.val (xs,x,d)∈choices.val (xs,x,d) := by
  let cs:=choices.val (xs,x,d)
  let ys:=cs.flatMap (fun p=>if fresh.val (xs,p) then [p] else [])
  change (ys++[x]).headD _=x ∨ (ys++[x]).headD _∈cs
  cases eq:ys with
  | nil=>exact Or.inl rfl
  | cons a l=>
    right
    have h : a∈ys:=eq ▸ List.Mem.head _
    obtain ⟨p,hp,k⟩:=List.mem_flatMap.mp h
    by_cases b:fresh.val (xs,p)=true
    · exact (by simpa [b] using k : a=p) ▸ hp
    · simp [b] at k

theorem selector (xs : List XY) (x : XY) (d : Frac) (hx : good x) (hd : proper d) (hs : ∀ p∈xs,good p)
    (uniq : (xs.map xy).Nodup) :
    good (select.val (xs,x,d)) ∧ xy (select.val (xs,x,d))=
      GenericPlacement.select (xs.map xy).toFinset (xy x) (val d) := by
  let k:=width.val xs.length
  let cs:=choices.val (xs,x,d)
  obtain ⟨hg,he⟩:=candidates_ok x d k hx hd
  change (∀ p∈cs,good p) at hg
  change cs.map xy=InsertionBox.candidates (xy x) (val d) k at he
  have hk : k=GenericPlacement.width (xs.map xy).toFinset := by
    simp [k,width_ok,GenericPlacement.width,List.toFinset_card_of_nodup uniq]
  constructor
  · rcases choose_mem xs x d with h|h
    · rw [h];exact hx
    · exact hg _ h
  · let tst (z : InsertionBox.Point) := decide (RationalGridInsertion.Fresh (xs.map xy).toFinset z)
    have eq (p : XY) (h:p∈cs) : fresh.val (xs,p)=tst (xy p) := by
      apply Bool.eq_iff_iff.mpr
      simpa [tst] using fresh_ok xs p (hg p h) hs
    unfold GenericPlacement.select
    rw [←hk,←he]
    exact readFirst xy (fun p=>fresh.val (xs,p)) tst cs x (whole 0 0,whole 0 0) eq

end MostLikelyDelaunay.CellSelect
