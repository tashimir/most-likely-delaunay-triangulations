-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationCycle
import MostLikelyDelaunay.CycleRecords
import MostLikelyDelaunay.OrthogonalOrder

namespace MostLikelyDelaunay.CellRealization

open CycleRecords RouteGeometry BarOutline

private theorem window_split {f a : Grid} {xs : List Grid} {w : Window} (h : w∈aux f a xs) :
    ∃ l r, xs=l++w.1.2::r ∧ w.1.1=l.getLastD a ∧ w.2=r.headD f := by
  induction xs generalizing a with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],xs,rfl,rfl,rfl⟩
    · obtain ⟨l,r,eq,p,q⟩ := ih h
      exact ⟨x::l,r,congrArg (x::·) eq,by simpa only [List.getLastD_cons] using p,q⟩

theorem interior_window {p x q : Grid} {xs : List Grid} (h : OrthogonalOrder.Three p x q xs) :
    ((p,x),q)∈windows xs := by
  obtain ⟨l,r,rfl⟩ := h
  unfold windows
  generalize (l++p::x::q::r).headD (0,0)=f
  generalize (l++p::x::q::r).getLastD (0,0)=a
  induction l generalizing a with
  | nil => exact List.Mem.tail _ (List.Mem.head _)
  | cons y l ih => exact List.Mem.tail _ (ih y)

theorem window_unique {xs : List Grid} (nd : xs.Nodup) {u v : Window}
    (hu : u∈windows xs) (hv : v∈windows xs) (eq : u.1.2=v.1.2) : u=v := by
  have aux_inj (ws : List Window) (hnd : (ws.map (fun w => w.1.2)).Nodup) (ha : u∈ws) (hb : v∈ws) : u=v := by
    induction ws with
    | nil => cases ha
    | cons z zs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hnd
      by_cases eqU : u=z
      · by_cases eqV : v=z
        · exact eqU.trans eqV.symm
        · have tail := (List.mem_cons.mp hb).resolve_left eqV
          exact False.elim (fresh (List.mem_map.mpr ⟨v,tail,eq.symm.trans (congrArg (fun w : Window => w.1.2) eqU)⟩))
      · have tail := (List.mem_cons.mp ha).resolve_left eqU
        by_cases eqV : v=z
        · exact False.elim (fresh (List.mem_map.mpr ⟨u,tail,eq.trans (congrArg (fun w : Window => w.1.2) eqV)⟩))
        · exact ih rest tail ((List.mem_cons.mp hb).resolve_left eqV)
  exact aux_inj (windows xs) (by rwa [middle]) hu hv

private theorem ends_ne {xs : List Grid} (nd : xs.Nodup) (sz : 2≤xs.length) (g h : Grid) :
    xs.getLastD g≠xs.headD h := by
  cases xs with
  | nil => simp at sz
  | cons a as =>
    have nonempty : as≠[] := by rintro rfl; simp at sz
    have tail : as.getLastD a∈as := by simp [List.getLast?_eq_some_getLast nonempty]
    intro eq
    simp only [List.getLastD_cons,List.headD_cons] at eq
    exact (List.nodup_cons.mp nd).1 (eq ▸ tail)

theorem window_values {xs : List Grid} (nd : xs.Nodup) (sz : 3≤xs.length) {w : Window}
    (hw : w∈windows xs) : w.1.1∈xs ∧ w.2∈xs ∧ w.1.1≠w.2 := by
  obtain ⟨l,r,eq,prev,nxt⟩ := window_split hw
  subst xs
  cases l with
  | nil =>
    cases r with
    | nil => simp at sz
    | cons b bs =>
      change w.1.1=(b::bs).getLastD w.1.2 at prev
      change w.2=b at nxt
      have hm : (b::bs).getLastD w.1.2 ∈ b::bs := by rw [List.getLastD_cons]; exact List.getLastD_mem_cons
      refine ⟨by rw [prev]; exact List.Mem.tail _ hm,by rw [nxt]; simp,?_⟩
      rw [prev,nxt]
      exact ends_ne (List.nodup_cons.mp nd).2 (by simp only [List.nil_append,List.length_cons] at sz ⊢; omega) _ (0,0)
  | cons a as =>
    cases r with
    | nil =>
      simp only [List.getLastD_cons] at prev
      change w.2=a at nxt
      have hnd := (List.nodup_append.mp nd).1
      have plen : 2≤(a::as).length := by simp only [List.length_append,List.length_cons,List.length_nil] at sz ⊢; omega
      have hm : as.getLastD a∈a::as := List.getLastD_mem_cons
      refine ⟨by rw [prev]; exact List.mem_append_left _ hm,by rw [nxt]; exact List.mem_append_left _ (by simp),?_⟩
      rw [prev,nxt]
      simpa only [List.getLastD_cons,List.headD_cons] using ends_ne hnd plen (0,0) (0,0)
    | cons b bs =>
      simp only [List.getLastD_cons] at prev
      change w.2=b at nxt
      have prior : w.1.1∈a::as := by rw [prev]; exact List.getLastD_mem_cons
      have later : w.2∈w.1.2::b::bs := by rw [nxt]; simp
      exact ⟨List.mem_append_left _ prior,List.mem_append_right _ later,
        fun h => (List.nodup_append.mp nd).2.2 _ prior _ later h⟩

private theorem aux_adjacent {f a : Grid} {xs : List Grid}
    (h : (a::(xs++[f])).IsChain adjacent) {w : Window} (hw : w∈aux f a xs) :
    adjacent w.1.2 w.1.1 ∧ adjacent w.1.2 w.2 := by
  induction xs generalizing a with
  | nil => cases hw
  | cons x xs ih =>
    have head := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hw with rfl|hw
    · refine ⟨reverse_adjacent head.1,?_⟩
      cases xs with
      | nil => exact (List.isChain_cons_cons.mp head.2).1
      | cons y ys => exact (List.isChain_cons_cons.mp head.2).1
    · exact ih head.2 hw

theorem window_adjacent {b : BarOutline.Bar} {w : Window} (hw : w∈windows (boundary b)) :
    adjacent w.1.2 w.1.1 ∧ adjacent w.1.2 w.2 := by
  obtain ⟨rest,h,chain⟩ := closed_boundary b
  generalize eq : boundary b = xs at *
  cases xs with
  | nil => cases hw
  | cons x xs =>
    have hx : start b=x := (List.cons.inj h.symm).1
    rw [hx] at chain
    have edge := chain.rel_getLast_head_of_append (by simp) (by simp)
    apply aux_adjacent _ hw
    exact List.isChain_cons_cons.mpr ⟨edge,chain⟩

theorem next_direction {p q : Grid} (h : adjacent p q) : next p (direction p q)=q := by
  obtain ⟨px,py⟩ := p; obtain ⟨qx,qy⟩ := q
  simp only [direction]
  split_ifs <;> simp only [next,Prod.mk.injEq] <;> simp only [adjacent] at * <;> omega

theorem window_directions {b : BarOutline.Bar} (well : RouteBoundary.WellFormed b)
    (ev : RouteInduced.EvenBar b) (sz : 3≤(boundary b).length) {w : Window} (hw : w∈windows (boundary b)) :
    let p := w.1.2
    direction p w.2≠direction p w.1.1 ∧ ∀ d : Dir, next p d∈boundary b →
      d=direction p w.2 ∨ d=direction p w.1.1 := by
  obtain ⟨pin,qin,ne⟩ := window_values (RouteBoundary.simple well) sz hw
  obtain ⟨hp,hq⟩ := window_adjacent hw
  have prev := next_direction hp
  have post := next_direction hq
  have mid : w.1.2∈boundary b := by rw [←middle (boundary b)]; exact List.mem_map.mpr ⟨w,hw,rfl⟩
  have dne : direction w.1.2 w.2≠direction w.1.2 w.1.1 := fun eq =>
    ne (prev.symm.trans ((congrArg (next w.1.2) eq.symm).trans post))
  refine ⟨dne,?_⟩
  intro d hd
  let got := neighborDirs (boundary b) w.1.2
  let pair : Finset Dir := {direction w.1.2 w.2,direction w.1.2 w.1.1}
  have sub : pair⊆got := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact mem_neighborDirs.mpr (by rw [post]; exact qin)
    · rw [Finset.mem_singleton.mp h]; exact mem_neighborDirs.mpr (by rw [prev]; exact pin)
  have eq : pair=got := Finset.eq_of_subset_of_card_le sub (by
    rw [show got.card=degree (boundary b) w.1.2 from neighbor_degree ..]
    exact (boundary_degree well ev mid).trans_eq (by simp [pair,dne]))
  have hin : d∈pair := eq ▸ mem_neighborDirs.mpr hd
  simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using hin

end MostLikelyDelaunay.CellRealization
