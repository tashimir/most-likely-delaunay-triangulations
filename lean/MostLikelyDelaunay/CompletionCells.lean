-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompletionMachine

namespace MostLikelyDelaunay.CompletionCells
open WordMachine TMCall LayoutCode LayoutLists LayoutIndex
open SiteFractions
open CompletionMachine (toXY fromXY toXY_val)
open GridCurves (Point)
open VoronoiSegment (sq)
open GridTheorem (Halted)

attribute [local irreducible] CompletionTheorem.output MarkCircle.centre
  CompletionMachine.complete

def origin : Point := (0,0)

def centreOf (c : List Point) : Point :=
  FaceCatalogue.circumcentre (c.headD origin) (c.tail.headD origin) (c.tail.tail.headD origin)

private def vertexA : Op (List Point) Point := hd origin
private def vertexB : Op (List Point) Point := tail.comp (hd origin)
private def vertexC : Op (List Point) Point := tail.comp (tail.comp (hd origin))

private def quad : Op (List Point) CellPredicates.Quad :=
  (vertexA.comp toXY).pair ((vertexB.comp toXY).pair ((vertexC.comp toXY).pair (vertexC.comp toXY)))

def cellCentre : Op (List Point) Point := (quad.comp MarkCircle.centre).comp fromXY

theorem cellCentre_val (c : List Point) : cellCentre.val c = centreOf c := by
  have ok : CellPredicates.Valid (quad.val c) :=
    ⟨(toXY_val _).1,(toXY_val _).1,(toXY_val _).1,(toXY_val _).1⟩
  have h := (MarkCircle.center_val (quad.val c) ok).2
  change xy (MarkCircle.centre.val (quad.val c)) = _
  rw [h]
  change FaceCatalogue.circumcentre (xy (toXY.val (c.headD origin)))
    (xy (toXY.val (c.tail.headD origin))) (xy (toXY.val (c.tail.tail.headD origin))) = _
  rw [(toXY_val _).2,(toXY_val _).2,(toXY_val _).2]
  rfl

private def sites : Op (List (List Point)) (List Point) := ((konst (0:ℕ)).pair var).comp snd.flatE

private theorem sites_val (cells : List (List Point)) : sites.val cells = cells.flatten := by
  change cells.flatMap (fun c => c) = _
  simp

private def chain : Op (List (List Point)) (List Point) :=
  (sites.pair (OpMap cellCentre)).comp CompletionMachine.complete

private theorem chain_val (cells : List (List Point)) :
    chain.val cells = CompletionTheorem.output cells.flatten (cells.map centreOf) := by
  change CompletionMachine.complete.val (sites.val cells,cells.map cellCentre.val) = _
  rw [CompletionMachine.complete_val,sites_val]
  congr 1
  exact List.map_congr_left fun c _ => cellCentre_val c

def complete : Op (List (List Point)) (List Point) where
  val cells := CompletionTheorem.output cells.flatten (cells.map centreOf)
  tm := chain.tm
  run cells := by rw [chain.run]; exact congrArg enc (chain_val cells)

theorem complete_val (cells : List (List Point)) :
    complete.val cells = CompletionTheorem.output cells.flatten (cells.map centreOf) :=
  rfl

def OnUnitCircle (o : Point) (c : List Point) : Prop := ∀ p ∈ c, sq p o = 1

structure Decision (cells : List (List Point)) : Prop where
  four : ∀ c ∈ cells, c.length = 4 ∧ c.Nodup ∧ ∃ o, OnUnitCircle o c
  apart : ∀ c ∈ cells, ∀ d ∈ cells, ∀ o e, OnUnitCircle o c → OnUnitCircle e d → o ≠ e →
    4 ≤ sq o e
  closed : ∀ c ∈ cells, ∀ d ∈ cells, ∀ o, OnUnitCircle o c → ∀ p ∈ d, sq p o ≤ 1 → p ∈ c

private theorem outside {o e p : Point} (hp : sq p e = 1) (far : 4 < sq o e) : 1 < sq p o := by
  by_contra h
  have h' := not_lt.mp h
  simp only [VoronoiSegment.sq] at hp far h'
  nlinarith [sq_nonneg (o.1-2*p.1+e.1),sq_nonneg (o.2-2*p.2+e.2)]

theorem Decision.append {cells₁ cells₂ : List (List Point)} (h₁ : Decision cells₁)
    (h₂ : Decision cells₂)
    (far : ∀ c ∈ cells₁, ∀ d ∈ cells₂, ∀ o e, OnUnitCircle o c → OnUnitCircle e d → 4 < sq o e) :
    Decision (cells₁ ++ cells₂) := by
  have far' (d) (hd : d ∈ cells₂) (c) (hc : c ∈ cells₁) (e o) (he : OnUnitCircle e d)
      (ho : OnUnitCircle o c) : 4 < sq e o := by
    have sym : sq e o = sq o e := by simp only [VoronoiSegment.sq]; ring
    rw [sym]
    exact far c hc d hd o e ho he
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact h₁.four c h
    · exact h₂.four c h
  · intro c hc d hd o e ho he ne
    rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hd with hd | hd
    · exact h₁.apart c hc d hd o e ho he ne
    · exact (far c hc d hd o e ho he).le
    · exact (far' c hc d hd o e ho he).le
    · exact h₂.apart c hc d hd o e ho he ne
  · intro c hc d hd o ho p hp le
    rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hd with hd | hd
    · exact h₁.closed c hc d hd o ho p hp le
    · obtain ⟨-,-,e,he⟩ := h₂.four d hd
      exact absurd le (not_le.mpr (outside (he p hp) (far c hc d hd o e ho he)))
    · obtain ⟨-,-,e,he⟩ := h₁.four d hd
      exact absurd le (not_le.mpr (outside (he p hp) (far' c hc d hd o e ho he)))
    · exact h₂.closed c hc d hd o ho p hp le

private theorem unique {a b d o : Point} (ha : sq a o = 1) (hb : sq b o = 1) (hd : sq d o = 1)
    (noncol : GridCurves.orient a b d ≠ 0) : FaceCatalogue.circumcentre a b d = o := by
  have det : 2*GridCurves.orient a b d ≠ 0 := mul_ne_zero two_ne_zero noncol
  simp only [VoronoiSegment.sq] at ha hb hd
  unfold FaceCatalogue.circumcentre
  apply Prod.ext
  · dsimp only
    rw [div_eq_iff det]
    simp only [GridCurves.normSq,GridCurves.orient]
    linear_combination (d.2-a.2)*(hb-ha)-(b.2-a.2)*(hd-ha)
  · dsimp only
    rw [div_eq_iff det]
    simp only [GridCurves.normSq,GridCurves.orient]
    linear_combination (b.1-a.1)*(hd-ha)-(d.1-a.1)*(hb-ha)

private theorem noncollinear {a b d o : Point} (ha : sq a o = 1) (hb : sq b o = 1)
    (hd : sq d o = 1) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : GridCurves.orient a b d ≠ 0 := by
  have real (x : Point) (hx : sq x o = 1) :
      ProtectedCells.distanceSq x (GridCurves.realPoint o) = 1 := by
    have e : RationalClearance.distSq o x = 1 := hx
    rw [FaceCatalogue.real_distance,e,Rat.cast_one]
  exact ProtectedCells.distinct_on_circle (real a ha) (real b hb) (real d hd) ab ad bd

theorem centre_eq {c : List Point} {o : Point} (len : c.length = 4) (nd : c.Nodup)
    (on : OnUnitCircle o c) : centreOf c = o := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,rest⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · have ha := on a (by simp)
    have hb := on b (by simp)
    have hd := on d (by simp)
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨ab,ad,-⟩,⟨bd,-⟩,-⟩ := nd
    exact unique ha hb hd (noncollinear ha hb hd ab ad bd)

theorem hypotheses {cells : List (List Point)} (D : Decision cells) :
    CompletionMachine.Hypotheses cells.flatten (cells.map centreOf) := by
  have own (c) (hc : c ∈ cells) : OnUnitCircle (centreOf c) c := by
    obtain ⟨len,nd,o,on⟩ := D.four c hc
    rw [centre_eq len nd on]
    exact on
  have centres (u) (hu : u ∈ (cells.map centreOf).toFinset) : ∃ c ∈ cells, centreOf c = u :=
    List.mem_map.mp (List.mem_toFinset.mp hu)
  have vertex (x) (hx : x ∈ cells.flatten.toFinset) : ∃ d ∈ cells, x ∈ d :=
    List.mem_flatten.mp (List.mem_toFinset.mp hx)
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu v hv ne
    obtain ⟨c,hc,rfl⟩ := centres u hu
    obtain ⟨d,hd,rfl⟩ := centres v hv
    exact D.apart c hc d hd _ _ (own c hc) (own d hd) ne
  · intro u hu x hx
    obtain ⟨c,hc,rfl⟩ := centres u hu
    obtain ⟨d,hd,xd⟩ := vertex x hx
    by_contra lt
    have inside := D.closed c hc d hd _ (own c hc) x xd (le_of_lt (not_le.mp lt))
    have := own c hc x inside
    exact lt (le_of_eq this.symm)
  · intro x hx
    obtain ⟨d,hd,xd⟩ := vertex x hx
    exact ⟨centreOf d,List.mem_toFinset.mpr (List.mem_map_of_mem hd),own d hd x xd⟩
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := centres u hu
    obtain ⟨len,nd,-⟩ := D.four c hc
    have eq : cells.flatten.toFinset.filter (fun x => sq x (centreOf c) = 1) = c.toFinset := by
      ext x
      simp only [Finset.mem_filter,List.mem_toFinset]
      constructor
      · rintro ⟨hx,h1⟩
        obtain ⟨d,hd,xd⟩ := List.mem_flatten.mp hx
        exact D.closed c hc d hd _ (own c hc) x xd h1.le
      · intro xc
        exact ⟨List.mem_flatten.mpr ⟨c,hc,xc⟩,own c hc x xc⟩
    rw [eq,List.toFinset_card_of_nodup nd,len]

theorem cell_completion : ∃ (R : Routine) (C k : ℕ),
    (∀ w : Word, ∃ out, Halted R w (C*(w.length+1)^k) out) ∧
    ∀ cells : List (List Point), Decision cells →
      let w := enc cells
      let out := CompletionTheorem.output cells.flatten (cells.map centreOf)
      CompletionTheorem.Specification cells.flatten (cells.map centreOf) ∧
      out.length ≤ 8*cells.length+4 ∧
      (∀ p ∈ out, RationalClearanceBits.pointBound p (C*(w.length+1)^k)) ∧
      Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨C,k,total,each⟩ := CompletionMachine.polynomial complete
  refine ⟨_,C,k,total,fun cells D => ?_⟩
  obtain ⟨halt,bits⟩ := each cells
  rw [complete_val] at halt bits
  have spec := CompletionMachine.specification (hypotheses D)
  refine ⟨spec,?_,bits,halt⟩
  obtain ⟨-,-,-,-,-,-,-,count⟩ := spec
  have card : (cells.map centreOf).toFinset.card ≤ cells.length :=
    (List.toFinset_card_le _).trans (List.length_map ..).le
  omega

end MostLikelyDelaunay.CompletionCells
