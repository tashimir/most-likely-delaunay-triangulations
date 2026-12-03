-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.FaceScan
import MostLikelyDelaunay.RationalOutput

namespace MostLikelyDelaunay.Faces
open FaceGeometry StabilityFaces StabilityGeneric
open LayoutCode Reduction
abbrev classifier := FaceScan.classifier
abbrev code := FaceCode.code
theorem code_inj {n : ℕ} {f g : Faces n} (hf : Fallback.Valid f)
    (hg : Fallback.Valid g) (eq : code n f=code n g) : f=g :=
  FaceCode.code_inj hf hg eq

private theorem get_ofFn {n : ℕ} (p : Fin n→GridCurves.Point) (i : Fin n) :
    get (List.ofFn p) i.val = p i := by simp [FaceGeometry.get,i.isLt]
private theorem Aok {n : ℕ} (p : Fin n→GridCurves.Point) (a b c : Fin n) :
    A.val (List.ofFn p,a.val,b.val,c.val)=GridCurves.orient (p a) (p b) (p c) := by
  simp only [area_val,get_ofFn]
private theorem Iok {n : ℕ} (p : Fin n→GridCurves.Point) (a b c j : Fin n) :
    I.val ((List.ofFn p,a.val,b.val,c.val),j.val)=GridCurves.incircle (p a) (p b) (p c) (p j) := by
  simp only [test_val,get_ofFn]
private theorem forall_lt {n : ℕ} {P : ℕ→Prop} : (∀ k<n,P k) ↔ ∀ i : Fin n,P i.val :=
  ⟨fun h i=>h i.val i.isLt,fun h k hk=>h ⟨k,hk⟩⟩

private theorem generic_iff {n : ℕ} (p : Fin n→GridCurves.Point) :
    FaceScan.generic.val (List.ofFn p)=true ↔
      NoCollinear (fun i=>GridCurves.realPoint (p i)) ∧ NoCocircular (fun i=>GridCurves.realPoint (p i)) := by
  have neq {a b : Fin n} : a.val≠b.val ↔ a≠b := not_congr Fin.ext_iff.symm
  rw [FaceScan.generic_val]
  simp only [List.length_ofFn,forall_lt,Aok,Iok,neq,NoCollinear,NoCocircular,
    area,test,GridCurves.orient_real,GridCurves.incircle_real,Rat.cast_ne_zero]
  constructor
  · intro h
    exact ⟨fun a b c ab ac bc=>(h a b c ab ac bc).1,
      fun a b c d ab ac ad bc bd cd=>(h a b c ab ac bc).2 d ad bd cd⟩
  · rintro ⟨hr,hc⟩ a b c ab ac bc
    exact ⟨hr a b c ab ac bc,fun j aj bj cj=>hc a b c j ab ac aj bc bj cj⟩

private theorem accept_eq {n : ℕ} (p : Fin n→GridCurves.Point)
    (col : NoCollinear (fun i=>GridCurves.realPoint (p i))) (a b c : Fin n) :
    FaceScan.accept.val (List.ofFn p,a.val,b.val,c.val) =
      FaceCode.selected n (LocalFaces.labelledTriangles (fun i=>GridCurves.realPoint (p i)) Finset.univ)
        (a.val,b.val,c.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [FaceScan.accept_val]
  simp only [FaceCode.selected,decide_eq_true_eq,FaceCode.labelled,List.length_ofFn,
    forall_lt,Aok,Iok]
  by_cases hab : a<b
  · by_cases hbc : b<c
    · have ar:=col a b c hab.ne (hab.trans hbc).ne hbc.ne
      rw [triangle_iff _ ar]
      simp only [EmptyAt, area,test,GridCurves.orient_real,GridCurves.incircle_real,←Rat.cast_mul,Rat.cast_nonpos]
    · simp [show ¬b.val<c.val from hbc]
  · simp [show ¬a.val<b.val from hab]

theorem ok {n : ℕ} (p : Fin n→GridCurves.Point) :
    classifier.val (List.ofFn p)=(RationalOutput.classify p).map (code n) := by
  classical
  rw [FaceScan.classifier_val,RationalOutput.correct,TypeClassifier.geometric]
  by_cases sg : FaceScan.generic.val (List.ofFn p)=true
  · have g:=(generic_iff p).1 sg
    rw [ite_eq_left sg,ite_eq_left g]
    apply congrArg some
    rw [FaceScan.faces_val,List.length_ofFn]
    apply List.filter_congr
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ha,hb,hc⟩:=(FaceCode.mem_triples n _).1 ht
    exact accept_eq p g.1 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  · have g:=((generic_iff p).not).1 sg
    simp [sg,g]

theorem labels_lt {n : ℕ} {f : Faces n} {t : FaceGeometry.Triple}
    (mem : t ∈ code n f) : t.1<n ∧ t.2.1<n ∧ t.2.2<n :=
  (FaceCode.mem_triples n t).1 (List.mem_filter.mp mem).1

private theorem flat_len {α β : Type} (f : α→ List β) (xs : List α) (m : ℕ)
    (h : ∀ x,(f x).length=m) : (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem length_le {n : ℕ} (f : Faces n) : (code n f).length≤n^3 := by
  apply (List.length_filter_le ..).trans_eq
  unfold FaceCode.triples
  rw [flat_len _ _ (n*n),List.length_range]
  · ring
  · intro a
    rw [List.length_map,flat_len _ _ n,List.length_range]
    intro b
    simp

end MostLikelyDelaunay.Faces
