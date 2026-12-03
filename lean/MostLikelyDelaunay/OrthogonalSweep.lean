-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.OrthogonalVisibility

namespace MostLikelyDelaunay.OrthogonalSweep

structure Event (E : Type) where
  west : List E
  incoming : List E
  outgoing : List E
  east : List E

def pre (v : Event E) := (v.west++v.incoming)++v.east
def post (v : Event E) := v.west++(v.outgoing++v.east)
def incident (v : Event E) := v.incoming++v.outgoing
def slice (v : Event E) := v.west++(incident v++v.east)

def cut [DecidableEq E] (wanted : List E) (all : List E) : List E × List E :=
  match wanted, all with
  | [], all => ([],all)
  | _::_, [] => ([],[])
  | a::as,b::bs =>
    let r := cut (if a=b then as else a::as) bs
    (b::r.1,r.2)

theorem cut_join [DecidableEq E] (wanted all : List E) : (cut wanted all).1++(cut wanted all).2=all := by
  induction all generalizing wanted with
  | nil => cases wanted <;> rfl
  | cons b bs ih =>
    cases wanted with
    | nil => rfl
    | cons a as => exact congrArg (b::·) (ih (if a=b then as else a::as))

theorem cut_sub [DecidableEq E] (head tail all : List E) (sub : (head++tail).Sublist all) :
    head.Sublist (cut head all).1 ∧ tail.Sublist (cut head all).2 := by
  induction all generalizing head with
  | nil =>
    have ab := List.sublist_nil.mp sub
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp ab
    exact ⟨.slnil,.slnil⟩
  | cons b bs ih =>
    cases head with
    | nil => exact ⟨.slnil,by simpa [cut] using sub⟩
    | cons a as =>
      by_cases same : a=b
      · subst b
        obtain ⟨l,r⟩ := ih _ (List.cons_sublist_cons.mp sub)
        simp only [cut,↓reduceIte]; exact ⟨l.cons_cons a,r⟩
      · have rest : ((a::as)++tail).Sublist bs := by
          rcases List.sublist_cons_iff.mp sub with h|⟨_,eq,_⟩
          · exact h
          · exact False.elim (same (List.cons.inj eq).1)
        obtain ⟨l,r⟩ := ih _ rest
        simp only [cut,same,↓reduceIte]; exact ⟨l.cons b,r⟩

def insert [DecidableEq E] (v : Event E) (all : List E) :=
  let p := cut (v.west++v.incoming) all
  p.1++(v.outgoing++p.2)

theorem step [DecidableEq E] (e : Event E) (all : List E) (sub : (pre e).Sublist all) :
    all.Sublist (insert e all) ∧ (slice e).Sublist (insert e all) ∧ (post e).Sublist (insert e all) := by
  obtain ⟨a,b⟩ := cut_sub (e.west++e.incoming) e.east all sub
  let p := cut (e.west++e.incoming) all
  have old : p.1++p.2=all := cut_join ..
  change all.Sublist (p.1++(e.outgoing++p.2)) ∧ _ ∧ _
  refine ⟨old ▸ List.Sublist.append (.refl _) (List.sublist_append_right ..),?_,?_⟩
  · simpa only [slice,incident,insert,List.append_assoc] using a.append ((List.Sublist.refl e.outgoing).append b)
  · exact ((List.sublist_append_left ..).trans a).append ((List.Sublist.refl e.outgoing).append b)

theorem member_insert [DecidableEq E] (v : Event E) (all : List E) (z : E) :
    z∈insert v all ↔ z∈v.outgoing ∨ z∈all := by
  have eq := congrArg (z∈·) (cut_join (v.west++v.incoming) all)
  unfold insert
  simp only [List.mem_append] at eq ⊢
  tauto

theorem insert_unique [DecidableEq E] (v : Event E) (all : List E) (ha : all.Nodup) (ho : v.outgoing.Nodup)
    (fresh : ∀ a∈v.outgoing, a∉all) : (insert v all).Nodup := by
  let p := cut (v.west++v.incoming) all
  have eq : p.1++p.2=all := cut_join ..
  rw [←eq] at ha fresh
  obtain ⟨l,r,dist⟩ := List.nodup_append.mp ha
  apply List.nodup_append.mpr
  refine ⟨l, List.nodup_append.mpr ⟨ho,r,?_⟩,?_⟩
  · intro a h b hb same
    subst b; exact fresh a h (List.mem_append_right _ hb)
  · intro a h b hb same
    subst b; rcases List.mem_append.mp hb with hot|old
    · exact fresh a hot (List.mem_append_left _ h)
    · exact dist a h a old rfl

def Valid (active seen : List E) : List (Event E) → Prop
  | [] => True
  | v::vs => pre v = active ∧ v.outgoing.Nodup ∧ (∀ a∈v.outgoing,a∉seen) ∧
      Valid (post v) (v.outgoing++seen) vs

def columns [DecidableEq E] (all : List E) : List (Event E) → List E
  | [] => all
  | v::vs => columns (insert v all) vs

theorem order [DecidableEq E] (active seen all : List E) (events : List (Event E))
    (va : Valid active seen events) (ac : active.Sublist all) (u : all.Nodup)
    (cov : ∀ a, a∈all ↔ a∈seen) :
    (columns all events).Nodup ∧ all.Sublist (columns all events) ∧
    ∀ v∈events,(slice v).Sublist (columns all events) := by
  induction events generalizing active seen all with
  | nil => exact ⟨u,.refl _,by simp⟩
  | cons v vs ih =>
    obtain ⟨ha,ho,fr,rest⟩ := va
    obtain ⟨past,current,next⟩ := step v all (ha ▸ ac)
    obtain ⟨u',grow,h⟩ := ih _ _ _ rest next
      (insert_unique v all u ho (fun a ha h => fr a ha ((cov a).mp h)))
      (by intro a; rw [member_insert,List.mem_append,cov])
    refine ⟨u',past.trans grow,fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl|hs
    · exact current.trans grow
    · exact h s hs

def sweepWork (width : ℕ) (seen : ℕ) : List (Event E) → ℕ
  | [] => (seen+1)*(width+1)
  | a::as => 20*(1+seen+a.west.length+a.incoming.length+a.outgoing.length)*(width+1) +
      sweepWork width (seen+a.outgoing.length) as

def entries : List (Event E) → ℕ
  | [] => 0
  | a::as => a.west.length+a.incoming.length+a.outgoing.length+a.east.length+entries as

theorem insert_size [DecidableEq E] (v : Event E) (all : List E) :
    (insert v all).length=all.length+v.outgoing.length := by
  have h := congrArg List.length (cut_join (v.west++v.incoming) all)
  simp only [insert,List.length_append] at h ⊢
  omega

theorem work_bound (width seen : ℕ) (vs : List (Event E)) :
    sweepWork width seen vs ≤ 20*(vs.length+1)*(seen+entries vs+1)*(width+1) := by
  induction vs generalizing seen with
  | nil => simp [sweepWork,entries]
  | cons v vs ih =>
    let top := seen+entries (v::vs)+1
    have localBound : 1+seen+v.west.length+v.incoming.length+v.outgoing.length ≤ top := by
      dsimp [top,entries]; omega
    have futureBound : (seen+v.outgoing.length)+entries vs+1≤top := by dsimp [top,entries]; omega
    have a := Nat.mul_le_mul_right (width+1) (Nat.mul_le_mul_left 20 localBound)
    have b := Nat.mul_le_mul_right (width+1) (Nat.mul_le_mul_left (20*(vs.length+1)) futureBound)
    have recCost := (ih (seen+v.outgoing.length)).trans b
    change _+_ ≤ 20*(vs.length+1+1)*top*(width+1)
    exact (Nat.add_le_add a recCost).trans_eq (by ring)

end MostLikelyDelaunay.OrthogonalSweep
