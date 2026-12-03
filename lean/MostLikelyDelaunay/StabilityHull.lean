-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.StabilityCompletion

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.StabilityHull
open IncirclePolynomial StabilityFaces StabilityCompletion CompletionTheorem

private theorem left_of_int (a b c x : Point) (pos : 0<orient a b c)
    (ins : x∈interior (convexHull ℝ ({a,b,c} : Set Point))) : 0<orient a b x := by
  let v : Fin 3→Point := ![a,b,c]
  have range : Set.range v=({a,b,c} : Set Point) := by
    ext w;constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp [v]
    · intro hw;rcases hw with h|h|h
      exacts [⟨0,h.symm⟩,⟨1,h.symm⟩,⟨2,h.symm⟩]
  have ab : a≠b := by rintro rfl;simp [orient] at pos
  have aa : orient a b a=0 := by simp [orient]
  have bb : orient a b b=0 := by unfold orient;ring
  have cv : Convex ℝ {z : Point | 0≤orient a b z} := by
    intro u hu w hw i j hi hj one
    change 0≤orient a b (i • u+j • w)
    have e : orient a b (i • u+j • w)=i*orient a b u+j*orient a b w := by
      simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination (a.1*b.2-a.2*b.1)*(-one)
    rw [e];exact add_nonneg (mul_nonneg hi hu) (mul_nonneg hj hw)
  have all (i) : 0≤orient a b (v i) := by fin_cases i; exacts [aa.ge,bb.ge,pos.le]
  have within := convexHull_min (s:=Set.range v) (t:={z : Point | 0≤orient a b z})
    (by rintro _ ⟨i,rfl⟩;exact all i) cv
  rw [←range] at ins
  have nn : 0≤orient a b x := within (interior_subset ins)
  apply lt_of_le_of_ne nn
  intro zero
  obtain ⟨⟨i,neg⟩,_⟩:=StabilityGuards.sides (p:=v) ab ins zero.symm
  exact neg.not_ge (all i)

theorem indices (ps cs : List GridCurves.Point) :
    let g:=GuardedCompletion.guards ps cs
    ∃ a b c : Labels ps cs, base ps cs a=GridCurves.realPoint g.left ∧
      base ps cs b=GridCurves.realPoint g.right ∧ base ps cs c=GridCurves.realPoint g.top := by
  intro g
  have sub (S : Finset GridCurves.Point) (bs : List CompletionBoxes.Box) : S⊆CompletionBoxes.finish S bs := by
    induction bs generalizing S with
    | nil => exact Finset.Subset.rfl
    | cons b bs ih => exact ((Finset.subset_insert ..).trans (ih _))
  have present (w) (mem : w∈[g.left,g.right,g.top]) : ∃ i : Labels ps cs, (output ps cs).get i=w := by
    apply List.mem_iff_get.mp
    apply List.mem_toFinset.mp;rw [same_completion]
    apply sub
    exact List.mem_toFinset.mpr (List.mem_append_right _ mem)
  obtain ⟨a,ea⟩:=present g.left (by simp)
  obtain ⟨b,eb⟩:=present g.right (by simp)
  obtain ⟨c,ec⟩:=present g.top (by simp)
  exact ⟨a,b,c,congrArg GridCurves.realPoint ea,congrArg GridCurves.realPoint eb,congrArg GridCurves.realPoint ec⟩

theorem stable {ps cs : List GridCurves.Point} (spec : Specification ps cs) :
    ∃ a b c : Labels ps cs, ∀ q : Sites (Labels ps cs), Preserves (base ps cs) q →
      0<area q a b c ∧ convexHull ℝ (Set.range q)=convexHull ℝ ({q a,q b,q c}:Set Point) ∧
      ∀ i, i≠a → i≠b → i≠c → q i∈interior (convexHull ℝ (Set.range q)) := by
  obtain ⟨a,b,c,ea,eb,ec⟩:=indices ps cs
  let p:=base ps cs
  have inj : Function.Injective p := fun _ _ eq =>
    (List.Nodup.get_inj_iff spec.1).mp (FaceCatalogue.point_injective eq)
  have pos : 0<area p a b c := by
    change 0<orient (base ps cs a) (base ps cs b) (base ps cs c)
    rw [ea,eb,ec,GridCurves.orient_real];exact_mod_cast spec.2.2.1
  have cycle (x y z : Point) : orient y z x=orient x y z := by unfold orient;ring
  refine ⟨a,b,c,?_⟩;intro q keep
  have members (j : Labels ps cs) (h : q j∈({q a,q b,q c}:Set Point)) :
      q j∈convexHull ℝ ({q a,q b,q c}:Set Point) := subset_convexHull ℝ _ h
  have interiorQ (i) (ia : i≠a) (ib : i≠b) (ic : i≠c) :
      q i∈interior (convexHull ℝ ({q a,q b,q c}:Set Point)) := by
    have ng : p i∉({p a,p b,p c}:Set Point) := by simp [inj.ne ia,inj.ne ib,inj.ne ic]
    have ins : p i∈interior (convexHull ℝ ({p a,p b,p c}:Set Point)) := by
      change base ps cs i∈interior (convexHull ℝ ({base ps cs a,base ps cs b,base ps cs c}:Set Point))
      change base ps cs i∉({base ps cs a,base ps cs b,base ps cs c}:Set Point) at ng
      rw [ea,eb,ec] at ng ⊢
      exact spec.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.get_mem ..)) ng
    have ab := left_of_int _ _ _ _ pos ins
    have reorder (x y z : Point) : ({y,z,x}:Set Point)={x,y,z} := by ext w;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
    have bc := left_of_int (p b) (p c) (p a) (p i) (by rw [cycle (p a) (p b) (p c)];exact pos) (by rw [reorder (p a) (p b) (p c)];exact ins)
    have ca := left_of_int (p c) (p a) (p b) (p i) (by rw [←cycle (p c) (p a) (p b)];exact pos)
      (by rw [←reorder (p c) (p a) (p b)];exact ins)
    exact FaceSites.triangle_interior (convex_convexHull ℝ _) (q a) (q b) (q c)
      (members a (by simp)) (members b (by simp)) (members c (by simp))
      ⟨((keep.orient a b i ab.ne').1.mp ab),((keep.orient b c i bc.ne').1.mp bc),((keep.orient c a i ca.ne').1.mp ca)⟩
  have eq : convexHull ℝ (Set.range q)=convexHull ℝ ({q a,q b,q c}:Set Point) := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨i,rfl⟩
      by_cases ia : i=a
      · exact members i (by simp [ia])
      by_cases ib : i=b
      · exact members i (by simp [ib])
      by_cases ic : i=c
      · exact members i (by simp [ic])
      exact interior_subset (interiorQ i ia ib ic)
    · apply convexHull_mono
      intro w hw;rcases hw with h|h|h
      exacts [⟨a,h.symm⟩,⟨b,h.symm⟩,⟨c,h.symm⟩]
  exact ⟨(keep.orient a b c pos.ne').1.mp pos,eq,fun i ia ib ic => eq ▸ interiorQ i ia ib ic⟩

end MostLikelyDelaunay.StabilityHull
