-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingOrient

namespace MostLikelyDelaunay.PlaneEmbeddingFlip

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingOrder PlaneEmbeddingOrient GridForest

def bits : (n : ℕ) → (Fin n → Bool) → Row n
  | 0,_ => false
  | n+1,f => (f 0,bits n (fun i => f i.succ))

theorem read_bits (f : Fin n → Bool) (i : Fin n) : readBit _ (bits n f) i=f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih _ _

def row (f : Fin n → Bool) : Row (n+1) := bits _ (Fin.lastCases false f)

theorem at_vertex (f : Fin n → Bool) (v : Fin n) : readBit _ (row f) v.castSucc=f v := by
  simp [row,read_bits]

private theorem locality (face : Port n → F) (p : Fin n) (b : Branch (Fin n) (Port n)) (f g : Fin n → Bool)
    (eq : ∀ v∈vertices b,f v=g v) (ok : Fits face (row f) p b) : Fits face (row g) p b := by
  induction b generalizing p with
  | tip _ => exact ok
  | node v l r hl hr =>
    obtain ⟨ord,lo,ro⟩ := ok
    have h := eq v (by simp [vertices])
    simp only [at_vertex] at ord
    constructor
    · simpa only [at_vertex,←h] using ord
    · exact ⟨hl _ (fun u hu => eq u (by simp [vertices,hu])) lo,
        hr _ (fun u hu => eq u (by simp [vertices,hu])) ro⟩

private theorem choose_branch (face : Port n → F) (p : Fin n) (b : Branch (Fin n) (Port n))
    (ok : Free face p b) (unique : (vertices b).Nodup) : ∃ f,Fits face (row f) p b := by
  induction b generalizing p with
  | tip _ => exact ⟨fun _ => false,ok⟩
  | node v l r hl hr =>
    obtain ⟨turn,lo,ro⟩ := ok
    have nodup : ({v}+(vertices l+vertices r)).Nodup := by simpa only [vertices,add_assoc] using unique
    obtain ⟨_,lr,outer⟩ := Multiset.nodup_add.mp nodup
    obtain ⟨lu,ru,apart⟩ := Multiset.nodup_add.mp lr
    obtain ⟨f,fl⟩ := hl _ lo lu
    obtain ⟨g,gr⟩ := hr _ ro ru
    obtain ⟨atV,orient⟩ : ∃ k : Bool,(if k then turns face v p (neighbour r) (neighbour l)
      else turns face v p (neighbour l) (neighbour r)) := by
      rcases turn with a|a
      · exact ⟨false,a⟩
      · exact ⟨true,a⟩
    let u : Fin n → Bool := fun i => if i=v then atV else if i∈vertices l then f i else g i
    refine ⟨u,?_,?_,?_⟩
    · simpa [u,at_vertex] using orient
    · apply locality _ _ _ f u _ fl
      intro i hi
      have ne : i≠v := by
        rintro rfl
        exact Multiset.disjoint_left.mp outer (by simp) (Multiset.mem_add.mpr (.inl hi))
      simp [u,hi,ne]
    · apply locality _ _ _ g u _ gr
      intro i hi
      have ne : i≠v := by
        rintro rfl
        exact Multiset.disjoint_left.mp outer (by simp) (Multiset.mem_add.mpr (.inr hi))
      have no : i∉vertices l := fun hl => Multiset.disjoint_left.mp apart hl hi
      simp [u,ne,no]

theorem realizes (es : Edges (Fin n)) (v : Fin n) (degree : ∀ i,(atVertex es i).length=3)
    (P : Component n) (h : (blocks es)[v]=some P) (face : Port n → F) (order : FaceOrder face es) :
    ∃ x c, Walk face c (perimeter x P) c := by
  obtain ⟨l,r⟩ := inherited _ _ degree face order v P h
  obtain ⟨dl,dr,apart⟩:= Multiset.nodup_add.mp (PlaneEmbeddingSize.no_duplicated_vertices _ _ _ h)
  obtain ⟨f,fl⟩:=choose_branch _ _ _ l dl
  obtain ⟨g,gr⟩:=choose_branch _ _ _ r dr
  let u : Fin n → Bool := fun z => if z∈vertices P.1 then f z else g z
  have left : Fits face (row u) (neighbour P.2) P.1 := by
    apply locality _ _ _ f u _ fl
    intro i hi; simp [u,hi]
  have right : Fits face (row u) (neighbour P.1) P.2 := by
    apply locality _ _ _ g u _ gr
    intro i hi
    have no : i∉vertices P.1 := fun a => Multiset.disjoint_left.mp apart a hi
    simp [u,no]
  exact ⟨row u,closed_perimeter _ _ _ left right⟩

end MostLikelyDelaunay.PlaneEmbeddingFlip
