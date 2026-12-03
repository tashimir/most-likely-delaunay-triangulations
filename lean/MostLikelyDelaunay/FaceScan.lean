-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.FaceGeometry
import MostLikelyDelaunay.FaceCode

namespace MostLikelyDelaunay.FaceScan
open LayoutCode BoxLists ExtractFaces BinaryOps FaceGeometry

def labels : Op Sites (List ℕ) := length.comp LayoutFrameTools.range
def triples : Op Sites (List Triple) := allPairs labels (allPairs labels labels)

theorem triples_val (xs : Sites) : triples.val xs=FaceCode.triples xs.length := rfl

def check4 : Op With Bool :=
  branch ((fst.R.pair snd).comp diff4) (nz I) (konst true)
def check3 : Op Ctx Bool :=
  branch (snd.comp diff3) (boolAnd (nz A) (every (fst.comp labels) check4)) (konst true)
def generic : Op Sites Bool := every triples check3

def accept : Op Ctx Bool := boolAnd (snd.comp ordered) (every (fst.comp labels) outside)

variable {α β : Type} [Rep α] [Rep β]
private def filterWith (l : Op α (List β)) (b : Op (α×β) Bool) : Op α (List β) where
  val z:=(l.val z).filter (fun i=>b.val (z,i))
  tm:=((var.pair l).comp (branch b (singletonC snd) (konst [])).flatE).tm
  run z:=by
    rw [((var.pair l).comp (branch b (singletonC snd) (konst [])).flatE).run]
    apply congrArg enc
    change (l.val z).flatMap (fun i=>if b.val (z,i) then [i] else [])=_
    generalize l.val z=xs
    induction xs with
    | nil=>rfl
    | cons x xs ih=>cases h:b.val (z,x) <;> simp [h,ih]

private def someOp (x : Op α β) : Op α (Option β) :=
  ⟨fun a=>some (x.val a),(singletonC x).tm,fun a=>(singletonC x).run a⟩

def faces := filterWith triples accept
def classifier : Op Sites (Option (List Triple)) := branch generic (someOp faces) (konst none)

theorem faces_val (xs : Sites) : faces.val xs=(FaceCode.triples xs.length).filter (fun t=>accept.val (xs,t)) := rfl
theorem classifier_val (xs : Sites) : classifier.val xs=if generic.val xs then some (faces.val xs) else none := rfl

theorem diff_val (t : Triple) : diff3.val t=true ↔ t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by
  simp only [diff3,boolAnd,neqN_val,Bool.and_eq_true,decide_eq_true_eq];rfl

theorem distinct_val (t : Triple) (j : ℕ) :
    diff4.val (t,j)=true ↔ t.1≠j ∧ t.2.1≠j ∧ t.2.2≠j := by
  simp only [diff4,boolAnd,neqN_val,Bool.and_eq_true,decide_eq_true_eq];rfl

theorem order_val (t : Triple) : ordered.val t=true ↔ t.1<t.2.1 ∧ t.2.1<t.2.2 := by
  simp only [ordered,boolAnd,ltN_val,Bool.and_eq_true,decide_eq_true_eq];rfl

theorem check4_val (xs : Sites) (t : Triple) (j : ℕ) :
    check4.val ((xs,t),j)=true ↔
      t.1≠j → t.2.1≠j → t.2.2≠j → I.val ((xs,t),j)≠0 := by
  change (if diff4.val (t,j) then (nz I).val ((xs,t),j) else true)=true ↔ _
  rw [nz_val]
  by_cases h:diff4.val (t,j)=true <;> simp [h] <;> grind [distinct_val]

theorem check3_val (xs : Sites) (t : Triple) :
    check3.val (xs,t)=true ↔ t.1≠t.2.1 → t.1≠t.2.2 → t.2.1≠t.2.2 →
      A.val (xs,t)≠0 ∧ ∀ j<xs.length,t.1≠j → t.2.1≠j → t.2.2≠j → I.val ((xs,t),j)≠0 := by
  change (if diff3.val t then (nz A).val (xs,t) && _ else true)=true ↔ _
  rw [nz_val]
  change (if diff3.val t then decide (_≠0) && (List.range xs.length).all (fun j=>check4.val ((xs,t),j)) else true)=true ↔ _
  by_cases h:diff3.val t=true <;> simp only [h,ite_true,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range,check4_val] <;> grind [diff_val]

theorem generic_val (xs : Sites) : generic.val xs=true ↔ ∀ a<xs.length,∀ b<xs.length,∀ c<xs.length,
    a≠b → a≠c → b≠c → A.val (xs,a,b,c)≠0 ∧ ∀ j<xs.length,a≠j → b≠j → c≠j → I.val ((xs,a,b,c),j)≠0 := by
  change (FaceCode.triples xs.length).all _=true ↔ _
  simp only [List.all_eq_true,FaceCode.mem_triples,check3_val]
  constructor
  · intro h a ha b hb c hc;exact h (a,b,c) ⟨ha,hb,hc⟩
  · rintro h ⟨a,b,c⟩ ⟨ha,hb,hc⟩;exact h a ha b hb c hc

theorem accept_val (xs : Sites) (t : Triple) : accept.val (xs,t)=true ↔
    t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ ∀ j<xs.length,A.val (xs,t)*I.val ((xs,t),j)≤0 := by
  change (ordered.val t && (List.range xs.length).all (fun j=>outside.val ((xs,t),j)))=true ↔ _
  have out (j : ℕ) : outside.val ((xs,t),j)=decide (A.val (xs,t)*I.val ((xs,t),j)≤0) := rfl
  simp only [Bool.and_eq_true,order_val,List.all_eq_true,List.mem_range,out,decide_eq_true_eq,and_assoc]

end MostLikelyDelaunay.FaceScan
