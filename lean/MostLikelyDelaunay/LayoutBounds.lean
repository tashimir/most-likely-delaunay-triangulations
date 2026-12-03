-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.LayoutFaces

namespace MostLikelyDelaunay.LayoutBounds
open LayoutCode LayoutFaces WordMachine CompileLists CompilePair CompileUnary GridEdgeListProducer

theorem pair_size (a b : Word) : (pairWord a b).length=2*a.length+1+b.length := by
  simp only [pairWord,List.length_append,Bootstrap.record_size]

theorem in_pack (a : α→Word) (x : α) {xs : List α} (h : x∈xs) : (a x).length≤(pack a xs).length := by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    change _≤(pairWord (a y) (pack a ys)).length
    rw [pair_size]
    obtain eq|mem:=List.mem_cons.mp h
    · subst x;omega
    · have z:=ih mem;omega

theorem pack_bound (a : α→Word) (xs : List α) (B : ℕ) (ok : ∀ x∈xs,(a x).length≤B) :
    (pack a xs).length≤xs.length*(2*B+1) := by
  induction xs with
  | nil=>simp [pack]
  | cons x xs ih=>
    have rest:=ih (fun t ht=>ok t (.tail _ ht))
    have hx:=ok x List.mem_cons_self
    change (pairWord (a x) (pack a xs)).length≤(xs.length+1)*(2*B+1)
    rw [pair_size,Nat.add_mul,one_mul];omega

def OuterBound (rs : Rotation) (M : ℕ) := ∀ row∈rs,∀ a∈row.2,a≤M
def Valid (d : Arc) (M : ℕ) := d.1≤M ∧ d.2≤M

theorem labels (rs : Rotation) : OuterBound rs (enc rs).length := by
  intro r hr a ha
  have row:=in_pack (@enc (ℕ×List ℕ) _) r hr
  have item:=in_pack (@enc ℕ _) a ha
  change (pairWord _ (pack enc r.2)).length≤(enc rs).length at row
  change (tally a).length≤_ at item
  rw [pair_size] at row
  simp only [tally,List.length_replicate] at item
  omega

theorem next_bound (xs : List ℕ) (a B : ℕ) (small : ∀ x∈xs,x≤B) (init : a≤B) : nextTo xs a≤B := by
  unfold nextTo
  cases h:((xs++xs).dropWhile (fun b=>b != a))[1]? with
  | none=>exact init
  | some b=>
    have hb:=List.mem_of_getElem? h
    have mem:=(List.dropWhile_sublist _).subset hb
    exact small b (by simpa using mem)

theorem step_safe (rs : Rotation) (M : ℕ) (h : OuterBound rs M) (d : Arc) (ok : Valid d M) :
    Valid (forward.val (rs,d)) M ∧ Valid (backward.val (rs,d)) M := by
  have nsb (v : ℕ) : ∀ x∈(rs.lookup v).getD [],x≤M := by
    cases val:rs.lookup v with
    | none=>simp
    | some s=>
      obtain ⟨l,r,split,_⟩:=List.lookup_eq_some_iff.mp val
      exact h (v,s) (by rw [split];simp)
  rw [forward_value,backward_value]
  exact ⟨⟨ok.2,next_bound _ _ _ (nsb _) ok.1⟩,
    ⟨next_bound _ _ _ (fun x hx=>nsb _ x (List.mem_reverse.mp hx)) ok.2,ok.1⟩⟩

theorem arc_size (d : Arc) : (enc d).length=2*d.1+1+d.2 := by
  change (pairWord (tally _) (tally _)).length=_
  simp only [pair_size,tally,List.length_replicate]

end MostLikelyDelaunay.LayoutBounds
