-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingProducer
import MostLikelyDelaunay.BitGridInputOrbitTransfer

namespace MostLikelyDelaunay.PlaneEmbeddingRotationRows

open PlaneEmbeddingXor PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingStars
  PlaneEmbeddingProducer PlaneEmbeddingOrder PlaneEmbeddingTree GridForest GridEdgeListProducer
  BitGridInputOrbitTransfer BitGridInputFaceReach

def RowSpec (es : Edges (Fin n)) (i : ℕ × List ℕ) :=
  ∃ v p a b : Fin n, i=(v.val,[p.val,a.val,b.val]) ∧ incident es v p a b

private theorem branch (es : Edges (Fin n)) (x : Row (n+1)) (p : Fin n) (b : Branch (Fin n) (Port n))
    (ok : Free es p b) : ∀ i∈orders x p.val b,RowSpec es i := by
  induction b generalizing p with
  | tip => simp [orders]
  | node v l r hl hr =>
    obtain ⟨head,left,right⟩:=ok
    intro i hi
    rcases List.mem_cons.mp hi with eq|child
    · subst i
      rw [peer_neighbour,peer_neighbour]
      split
      · exact ⟨v,p,_,_,rfl,by unfold incident at head ⊢;rw [head];ac_rfl⟩
      · exact ⟨v,p,_,_,rfl,head⟩
    · rcases List.mem_append.mp child with h|h
      · exact hl _ left _ h
      · exact hr _ right _ h

theorem members (es : Edges (Fin n)) (degree : ∀ u,(atVertex es u).length=3)
    (v : Fin n) (P : Component n) (hp : (blocks es)[v]=some P) (x : Row (n+1)) :
    ∀ i∈output x P,RowSpec es i := by
  obtain ⟨lo,ro⟩:=inherited es _ degree _ _ hp
  intro i h
  rcases List.mem_append.mp h with l|r
  · exact branch _ _ _ _ lo _ (by simpa [peer_neighbour] using l)
  · exact branch _ _ _ _ ro _ (by simpa [peer_neighbour] using r)

section
variable {es : Edges (Fin n)} {v : Fin n} (degree : ∀ u,(atVertex es u).length=3)
   (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P) (x : Row (n+1))

include degree hp in
theorem at_dart (d : Dart es v) :
    ∃ p a b : Fin n, (output x P).lookup d.val.2.val=some [p.val,a.val,b.val] ∧
      incident es d.val.2 p a b := by
  have yIn := (presence es v d.val.2 P hp x).2 ((dart_key es d.val d.property.1).symm.trans d.property.2)
  obtain ⟨i,hi,eq⟩:=List.mem_map.mp yIn
  obtain ⟨y,p,a,b,h,triple⟩:=members es degree v P hp x i hi
  subst i
  have same : y=d.val.2 := Fin.ext eq
  subst y
  exact ⟨p,a,b,lookup_of_member _ (output_nodup _ _ _ hp _) hi,triple⟩

private theorem out_port (v p a b z : Fin n) (h : incident es v p a b) :
    (v,z)∈darts es ↔ z=p ∨ z=a ∨ z=b := by
  have atv : (v,z)∈darts es ↔ (v,z)∈(↑(atVertex es v) : Multiset (Port n)) := by
    change _ ↔ (v,z)∈atVertex es v
    simp [atVertex]
  rw [atv,h]
  simp

private theorem swap_dart (d : Port n) (h : d∈darts es) : d.swap∈darts es := by
  rw [dart_mem] at *
  simpa only [Prod.swap_swap] using h.symm

include degree simple hp in
private theorem turns (d : Dart es v) :
    ∃ w : Fin n,incidence (output x P) d.val.1 d.val.2 w ∧ (d.val.2,w)∈darts es ∧ w≠d.val.1 := by
  obtain ⟨p,a,b,look,h⟩ := at_dart degree hp x d
  obtain ⟨pa,pb,ab⟩:=different es simple _ _ _ _ h
  obtain ⟨sa,sb,sc⟩:=cyclic_steps _ _ _ pa pb ab
  have orig : d.val.1=p ∨ d.val.1=a ∨ d.val.1=b :=
    (out_port _ _ _ _ _ h).1 (swap_dart _ d.property.1)
  simp only [incidence,look,Option.getD_some]
  rcases orig with eq|eq|eq
  · exact ⟨a,eq ▸ sa,(out_port _ _ _ _ _ h).2 (by simp),fun e => pa (by rw [←eq,←e])⟩
  · exact ⟨b,eq ▸ sb,(out_port _ _ _ _ _ h).2 (by simp),fun e => ab (by rw [←eq,←e])⟩
  · exact ⟨p,eq ▸ sc,(out_port _ _ _ _ _ h).2 (by simp),fun e => pb (by rw [←eq,e])⟩

def turn (d : Dart es v) : Fin n :=
  ⟨nextTo (((output x P).lookup d.val.2.val).getD []) d.val.1.val,by
     obtain ⟨w,hw,_,_⟩:=turns degree simple hp x d
     unfold incidence at hw;rw [hw];exact w.isLt⟩

theorem turn_ok (d : Dart es v) : (d.val.2,turn degree simple hp x d)∈darts es ∧
    turn degree simple hp x d ≠ d.val.1 := by
  obtain ⟨w,hw,h,ne⟩:=turns degree simple hp x d
  have same : turn degree simple hp x d=w := Fin.ext hw
  exact same ▸ ⟨h,ne⟩

def forward (d : Dart es v) : Dart es v :=
  ⟨(d.val.2, turn degree simple hp x d), (turn_ok degree simple hp x d).1,
    ((dart_key es d.val d.property.1).symm.trans d.property.2)⟩

theorem forward_head (d : Dart es v) : (forward degree simple hp x d).val.1=d.val.2 := rfl

theorem forward_back (d : Dart es v) : (forward degree simple hp x d).val.2 ≠ d.val.1 :=
  (turn_ok degree simple hp x d).2

theorem forward_incidence (d : Dart es v) :
    incidence (output x P) d.val.1 d.val.2 (forward degree simple hp x d).val.2 := rfl

private theorem cyclic_injective {p a b : Fin n} (pa : p.val≠a.val) (pb : p.val≠b.val) (ab : a.val≠b.val)
    (u w : Fin n) (hu : u=p ∨ u=a ∨ u=b) (hw : w=p ∨ w=a ∨ w=b)
    (eq : nextTo [p.val,a.val,b.val] u.val=nextTo [p.val,a.val,b.val] w.val) : u=w := by
  obtain ⟨A,B,C⟩:=cyclic_steps _ _ _ pa pb ab
  rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> simp_all

theorem forward_injective : Function.Injective (forward degree simple hp x) := by
  intro d e eq
  obtain ⟨⟨u,y⟩,hu⟩:=d
  obtain ⟨⟨w,z⟩,hw⟩:=e
  have heads : y=z := congrArg (fun d : Dart es v => d.val.1) eq
  subst z
  obtain ⟨p,a,b,look,h⟩:=at_dart degree hp x ⟨(u,y),hu⟩
  obtain ⟨pa,pb,ab⟩:=different es simple _ _ _ _ h
  have su := (out_port y p a b u h).1 (swap_dart (u,y) hu.1)
  have sw := (out_port y p a b w h).1 (swap_dart (w,y) hw.1)
  have same := congrArg (fun d : Dart es v => d.val.2.val) eq
  change nextTo (((output x P).lookup y.val).getD []) u.val=nextTo (((output x P).lookup y.val).getD []) w.val at same
  change (output x P).lookup y.val=some [p.val,a.val,b.val] at look
  simp only [look,Option.getD_some] at same
  exact Subtype.ext (Prod.ext (cyclic_injective pa pb ab u w su sw same) rfl)

theorem forward_bijective : Function.Bijective (forward degree simple hp x) :=
  Finite.injective_iff_bijective.mp (forward_injective degree simple hp x)

noncomputable def permutation : Equiv.Perm (Dart es v) :=
  Equiv.ofBijective (forward degree simple hp x) (forward_bijective degree simple hp x)

end

end MostLikelyDelaunay.PlaneEmbeddingRotationRows
