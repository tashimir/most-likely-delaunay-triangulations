-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PlacedCells

namespace MostLikelyDelaunay.PlacedValidity
open Enumerated LayoutCode SiteFractions PlacedCells SiteCells SitePowers
open MarkCells BinaryOps
open SiteTranslate (move move_val)

theorem good_cell (d : N) (a : Data) (ok : valid a) {p} (hp:p∈cellSites.val (d,a)) : good p := by
  change p∈((verticesCode native).val a).map (fun v=>move.val (d,v)) at hp
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hp
  exact (move_val d v ((four native a ok).2 v hv)).1

def ValidGroup (vs : Group) := ∀ cell∈vs,∀ p∈cell,good p

theorem good_group (r : N) (s : CellOutput) (i : ℕ) (e : Entry) : ValidGroup (group.val ((r,s),i,e)) := by
  let t:=dyadic.val e.1
  let u:=dyadic.val e.2.1
  let x:N:=⟨(r.n+r.n+4)*i⟩
  intro leaf hl p hp
  change leaf∈(s.1.1.map (fun v=>(t,v))++s.1.2.map (fun v=>(u,v))).map (fun a=>cellSites.val (x,a)) at hl
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
  apply good_cell x a _ hp
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
    exact pow_ne_zero _ (by decide : (2:ℕ)≠0)
  · obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
    exact pow_ne_zero _ (by decide : (2:ℕ)≠0)

theorem groups (s : CellOutput) (cap : ℕ) {b} (hb:b∈PlacedCells.groups.val (cap,s)) : ValidGroup b := by
  let rs:=SiteEnsemble.rows.val (cap,s)
  let r:=SiteRadius.radius.val rs
  let es:=CellColumns.tag ((0,0,0):Entry)
  change b∈(es.val (SiteSchedule.enumerate.val cap)).map (fun k=>group.val ((r,s),k)) at hb
  obtain ⟨⟨i,e⟩,_,rfl⟩:=List.mem_map.mp hb
  exact good_group r s i e

end MostLikelyDelaunay.PlacedValidity
