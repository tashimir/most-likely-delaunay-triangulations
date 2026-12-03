-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompletionTape
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.CompletionMachine
open WordMachine TMCall LayoutCode LayoutLists SiteFractions
open GridCurves (Point)
open VoronoiSegment (sq)
open GridTheorem (Halted)

attribute [local irreducible] CompletionTape.complete CompletionTheorem.output

theorem clocked (m : Machine) : ∃ C k : ℕ, ∀ w : Word,
    Halted (CellHalting.routine m) w (C*(w.length+1)^k) (execute m w []).val ∧
    (execute m w []).val.length ≤ C*(w.length+1)^k := by
  obtain ⟨C₁,k₁,steps⟩ := CellHalting.polynomial_steps m
  obtain ⟨C₂,k₂,size⟩ := cost m
  refine ⟨C₁+C₂,max k₁ k₂,fun w => ?_⟩
  have grow (C k : ℕ) (hk : k ≤ max k₁ k₂) (hC : C ≤ C₁+C₂) :
      C*(w.length+1)^k ≤ (C₁+C₂)*(w.length+1)^(max k₁ k₂) :=
    Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
  obtain ⟨n,z,le,path,halt,e⟩ := steps w []
  have hs := size w []
  rw [List.length_nil,Nat.add_zero] at le hs
  refine ⟨⟨n,z,le.trans (grow C₁ k₁ (le_max_left ..) (Nat.le_add_right ..)),path,halt,e⟩,?_⟩
  exact ((Nat.le_add_right _ _).trans hs).trans (grow C₂ k₂ (le_max_right ..) (Nat.le_add_left ..))

private theorem fields (f : Frac) :
    f.1.1.n.bits.length+f.1.2.n.bits.length+f.2.n.bits.length ≤ (enc f).length := by
  change _ ≤ (TMRegisterScan.record (TMRegisterScan.record f.1.1.n.bits ++
    f.1.2.n.bits) ++ f.2.n.bits).length
  simp only [List.length_append,Bootstrap.record_size]
  omega

theorem height_le (q : ℚ) : RationalClearance.height q ≤ 2^(enc q).length := by
  have two (n : ℕ) : n < 2^n.bits.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self n
  have h := fields (SiteRead.fraction q)
  have num : q.num.natAbs.bits.length ≤ (SiteRead.fraction q).1.1.n.bits.length+
      (SiteRead.fraction q).1.2.n.bits.length := by
    by_cases hn : q.num < 0 <;> simp [SiteRead.fraction,hn]
  have den : (SiteRead.fraction q).2.n = q.den := rfl
  change _ ≤ 2^(enc (SiteRead.fraction q)).length
  apply max_le
  · exact (two _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (two _).le.trans (Nat.pow_le_pow_right (by decide) (by rw [den] at h; omega))

theorem point_bound (p : Point) : RationalClearanceBits.pointBound p (enc p).length := by
  have e : (enc p).length = 2*(enc p.1).length+1+(enc p.2).length := by
    change (TMRegisterScan.record (enc p.1) ++ enc p.2).length = _
    simp only [List.length_append,Bootstrap.record_size]
  exact ⟨(height_le p.1).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (height_le p.2).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem member_le {α : Type} [Rep α] {x : α} {xs : List α} (h : x ∈ xs) :
    (enc x).length ≤ (enc xs).length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    have e : (enc (y::ys)).length = 2*(enc y).length+1+(enc ys).length := by
      change (CompileLists.pack enc ([y]++ys)).length =
        2*(enc y).length+1+(CompileLists.pack enc ys).length
      have one : (CompileLists.pack enc [y]).length = 2*(enc y).length+1 := by
        simp [CompileLists.pack,Bootstrap.record_size]
      rw [CompileLists.pack_append,List.length_append,one]
    rcases List.mem_cons.mp h with rfl | t
    · omega
    · have := ih t
      omega

theorem polynomial {α : Type} [Rep α] (p : Op α (List Point)) : ∃ C k : ℕ,
    (∀ w : Word, ∃ out, Halted (CellHalting.routine p.tm) w (C*(w.length+1)^k) out) ∧
    ∀ x : α, Halted (CellHalting.routine p.tm) (enc x) (C*((enc x).length+1)^k)
        (enc (p.val x)) ∧
      ∀ q ∈ p.val x, RationalClearanceBits.pointBound q (C*((enc x).length+1)^k) := by
  obtain ⟨C,k,h⟩ := clocked p.tm
  refine ⟨C,k,fun w => ⟨_,(h w).1⟩,fun x => ?_⟩
  obtain ⟨halt,size⟩ := h (enc x)
  rw [p.run] at halt size
  exact ⟨halt,fun q hq => CompletionBudget.point_mono (point_bound q) ((member_le hq).trans size)⟩

def toXY : Op Point XY :=
  (fst.comp RationalMachine.physical).pair (snd.comp RationalMachine.physical)

theorem toXY_val (p : Point) : good (toXY.val p) ∧ xy (toXY.val p) = p := by
  have a := SiteRead.reads p.1
  have b := SiteRead.reads p.2
  exact ⟨⟨a.1,b.1⟩,Prod.ext a.2 b.2⟩

def fromXY : Op XY Point :=
  (fst.comp RationalMachine.asRat).pair (snd.comp RationalMachine.asRat)

theorem fromXY_val (p : XY) : fromXY.val p = xy p := rfl

private def chain : Op (List Point × List Point) (List Point) :=
  ((fst.comp (OpMap toXY)).pair (snd.comp (OpMap toXY))).comp
    (CompletionTape.complete.comp (OpMap fromXY))

private theorem back (xs : List Point) : (xs.map toXY.val).map xy = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun p _ => (toXY_val p).2

private theorem chain_val (ps cs : List Point) :
    chain.val (ps,cs) = CompletionTheorem.output ps cs := by
  have good_of (xs : List Point) : ∀ x ∈ xs.map toXY.val, good x := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact (toXY_val p).1
  have e := (CompletionTape.coordinates (ps.map toXY.val) (cs.map toXY.val)
    (good_of ps) (good_of cs)).2
  rw [back,back] at e
  change (CompletionTape.complete.val (ps.map toXY.val,cs.map toXY.val)).map fromXY.val = _
  rw [← e]
  exact List.map_congr_left fun p _ => fromXY_val p

def complete : Op (List Point × List Point) (List Point) where
  val x := CompletionTheorem.output x.1 x.2
  tm := chain.tm
  run x := by rw [chain.run]; exact congrArg enc (chain_val x.1 x.2)

theorem complete_val (ps cs : List Point) : complete.val (ps,cs) = CompletionTheorem.output ps cs :=
  rfl

def Hypotheses (ps cs : List Point) : Prop :=
  (∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v) ∧
  (∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c) ∧
  (∀ x ∈ ps.toFinset, ∃ c ∈ cs.toFinset, sq x c = 1) ∧
  (∀ c ∈ cs.toFinset, (ps.toFinset.filter (fun x => sq x c = 1)).card = 4)

theorem specification {ps cs : List Point} (h : Hypotheses ps cs) :
    CompletionTheorem.Specification ps cs := by
  obtain ⟨_,_,main⟩ := CompletionTheorem.cell_completion_cost
  exact (main ps cs h.1 h.2.1 h.2.2.1 h.2.2.2).1

theorem cell_completion_sites : ∃ (R : Routine) (C k : ℕ),
    (∀ w : Word, ∃ out, Halted R w (C*(w.length+1)^k) out) ∧
    ∀ ps cs : List Point,
      let w := enc (ps,cs)
      let out := CompletionTheorem.output ps cs
      (Hypotheses ps cs → CompletionTheorem.Specification ps cs) ∧
      (∀ p ∈ out, RationalClearanceBits.pointBound p (C*(w.length+1)^k)) ∧
      Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨C,k,total,each⟩ := polynomial complete
  refine ⟨_,C,k,total,fun ps cs => ?_⟩
  obtain ⟨halt,bits⟩ := each (ps,cs)
  rw [complete_val] at halt bits
  exact ⟨specification,bits,halt⟩

end MostLikelyDelaunay.CompletionMachine
