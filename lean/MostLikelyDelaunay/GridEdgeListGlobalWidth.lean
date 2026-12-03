-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridEdgeListWidth

namespace MostLikelyDelaunay.GridEdgeListProducer
open PlaneEmbeddingForest

private theorem map_result {A B : Type} (f : A → Option B) (as : List A) {bs}
    (h : as.mapM f=some bs) : bs.length=as.length ∧ ∀ b∈bs,∃ a∈as,f a=some b := by
  induction as generalizing bs with
  | nil => simp at h; subst bs; simp
  | cons a as ih =>
    cases u : f a with
    | none => simp [u] at h
    | some v =>
      cases z : as.mapM f with
      | none => simp [u,z] at h
      | some xs =>
        simp [u,z] at h
        subst bs
        obtain ⟨len,all⟩ := ih z
        refine ⟨by simp [len],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|old
        · exact ⟨a,List.mem_cons_self ..,u⟩
        · obtain ⟨y,hy,eq⟩ := all _ old; exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

private theorem lookup_mem (as : List (ℕ × Coord)) (v : ℕ) {p} (h : as.lookup v=some p) :
    (v,p)∈as := by
  induction as with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨u,q⟩ := a
    by_cases same : v=u
    · subst u; simp [List.lookup] at h; subst p; simp
    · have h' : as.lookup v=some p := by simpa [List.lookup,beq_eq_false_iff_ne.mpr same] using h
      exact List.mem_cons_of_mem _ (ih h')

private theorem packed (bound : ℕ) (positive : 0<bound) (cs : List (List (ℕ × Coord)))
    (small : ∀ c∈cs,∀ p∈c,p.2.1<bound ∧ p.2.2<bound) (off : ℕ) {q} (h : q∈combine cs off) :
    q.2.1<off+cs.length*bound ∧ q.2.2<bound := by
  induction cs generalizing off with
  | nil => simp [combine] at h
  | cons c cs ih =>
    let jump := (c.map (fun p => p.2.1)).max?.getD 0+1
    have step : jump≤bound := by
      change _+1≤_
      cases eq : (c.map (fun p => p.2.1)).max? with
      | none => simp; omega
      | some max =>
        obtain ⟨p,pm,hp⟩ := List.mem_map.mp (List.max?_mem eq)
        simp only [Option.getD_some,←hp]; have := (small c (by simp) p pm).1; omega
    rcases List.mem_append.mp h with here|tail
    · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp here
      have ok := small c (by simp) p pm
      simp only [List.length_cons,Nat.succ_mul]; exact ⟨by omega,ok.2⟩
    · have ok := ih (fun a ha => small a (by simp [ha])) (off+jump) tail
      simp only [List.length_cons,Nat.succ_mul]
      exact ⟨by omega,ok.2⟩

theorem positions_width (es : List (Port n)) {ps : List Coord} (success : positions es=some ps)
    {q : Coord} (hq : q∈ps) : q.1<2^(15*n+4) ∧ q.2<2^(15*n+4) := by
  let ids := (List.finRange n).filter (fun v => decide (key es v=v))
  let act (v : Fin n) : Option (List (ℕ × Coord)) := do
    let rs ← rotation es v
    component n rs
  change ((ids.mapM act).bind fun cs => (List.finRange n).mapM (fun v => (combine cs 0).lookup v.val))=some ps at success
  cases h : ids.mapM act with
  | none => simp [h] at success
  | some cs =>
    simp [h] at success
    obtain ⟨num,each⟩ := map_result _ ids h
    obtain ⟨_,all⟩ := map_result _ _ success
    obtain ⟨u,_,hu⟩ := all _ hq
    have mem := lookup_mem _ u.val hu
    have len : cs.length≤n := by rw [num]; simpa using List.length_filter_le (fun v : Fin n => decide (key es v=v)) (List.finRange n)
    have sm (c) (hc : c∈cs) (p) (hp : p∈c) : p.2.1<maxLocal n ∧ p.2.2<maxLocal n := by
      obtain ⟨v,_,hv⟩ := each _ hc
      cases hr : rotation es v with
      | none => simp [act,hr] at hv
      | some rs =>
        have hh : component n rs=some c := by simpa [act,hr] using hv
        exact component_bound _ _ hr hh hp
    obtain ⟨a,b⟩ := packed _ (Nat.pow_pos (by decide)) cs sm 0 mem
    have small : cs.length*maxLocal n ≤ 2^(15*n+4) := by
      calc
        cs.length*maxLocal n ≤ 2^(n+1)*2^(14*n+3) :=
          Nat.mul_le_mul_right _ (len.trans ((Nat.lt_two_pow_self : n<2^n).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = _ := by rw [←pow_add]; congr 1; omega
    have ysmall : maxLocal n≤2^(15*n+4) := Nat.pow_le_pow_right (by decide) (by omega : 14*n+3≤15*n+4)
    exact ⟨(by simpa only [Nat.zero_add] using a.trans_le (Nat.zero_add _ ▸ small)),b.trans_le ysmall⟩

end MostLikelyDelaunay.GridEdgeListProducer
