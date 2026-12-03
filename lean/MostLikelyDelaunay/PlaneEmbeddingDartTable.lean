-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingRotationRows

namespace MostLikelyDelaunay.PlaneEmbeddingDartTable

open PlaneEmbeddingXor PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingStars
  PlaneEmbeddingProducer PlaneEmbeddingOrder PlaneEmbeddingTree GridForest GridEdgeListProducer
  BitGridInputOrbitTransfer BitGridInputFaceReach PlaneEmbeddingRotationRows

def numeric (d : Port n) : Arc := (d.1.val,d.2.val)

private theorem inTriple {es : Edges (Fin n)} {v p a b z : Fin n} (h : incident es v p a b) :
    (v,z)∈darts es ↔ z=p ∨ z=a ∨ z=b := by
  have atv : (v,z)∈darts es ↔ (v,z)∈(↑(atVertex es v) : Multiset (Port n)) := by
    change _ ↔ (v,z)∈atVertex es v
    simp [atVertex]
  rw [atv,h]
  simp

private theorem source_in {rs : Rotation} {d : Arc} (h : d∈arcRows rs) : d.1 ∈rs.map Prod.fst := by
  obtain ⟨q,hm,hq⟩:=List.mem_flatMap.mp h
  obtain ⟨z,_,eq⟩:=List.mem_map.mp hq
  subst d
  exact List.mem_map.mpr ⟨q,hm,rfl⟩

private theorem nd {es : Edges (Fin n)} (simple : (darts es).Nodup) (rs : Rotation)
    (keys : (rs.map Prod.fst).Nodup) (spec : ∀ q∈rs,RowSpec es q) : (arcRows rs).Nodup := by
  induction rs with
  | nil => simp [arcRows]
  | cons q rs ih =>
    obtain ⟨outside,unique⟩:=List.nodup_cons.mp keys
    have con := spec q (by simp)
    obtain ⟨v,p,a,b,eq,triple⟩:=con
    subst q
    obtain ⟨pa,pb,ab⟩:=different es simple _ _ _ _ triple
    change (([(v.val,p.val),(v.val,a.val),(v.val,b.val)])++arcRows rs).Nodup
    refine List.nodup_append.mpr ⟨by simp [pa,pb,ab],ih unique (fun i hi => spec i (by simp [hi])),?_⟩
    intro l hl r hr eq
    subst r
    have src := source_in hr
    rcases List.mem_cons.mp hl with rfl|h
    · exact outside src
    rcases List.mem_cons.mp h with rfl|h
    · exact outside src
    rcases List.mem_singleton.mp h with rfl
    exact outside src

private theorem length_triples {es : Edges (Fin n)} (rs : Rotation) (spec : ∀ r∈rs,RowSpec es r) :
    (arcRows rs).length=3*rs.length := by
  induction rs with
  | nil => rfl
  | cons q rs ih =>
    obtain ⟨v,p,a,b,eq,_⟩:=spec q (by simp)
    subst q
    have k:=ih (fun i hi => spec i (by simp [hi]))
    simp [arcRows] at k ⊢
    omega

section

variable {es : Edges (Fin n)} {v : Fin n} (degree : ∀ u,(atVertex es u).length=3)
   (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P) (x : Row (n+1))

include degree simple hp in
theorem table_nodup : (arcRows (output x P)).Nodup :=
  nd simple _ (output_nodup es v P hp x) (members es degree v P hp x)

include degree hp in
theorem table_size : (arcRows (output x P)).length=3*(nodes P).card := by
  rw [length_triples _ (members es degree v P hp x)]
  have eq:= congrArg Multiset.card (output_keys x P)
  exact congrArg (3*·) (by simpa [projected] using eq : (output x P).length=(nodes P).card)

include degree hp in
theorem table_mem (d : Arc) :
    d∈arcRows (output x P) ↔ ∃ a : Dart es v, numeric a.val=d := by
  constructor
  · intro h
    obtain ⟨q,hr,hq⟩:=List.mem_flatMap.mp h
    obtain ⟨z,hz,eq⟩:=List.mem_map.mp hq
    subst d
    obtain ⟨y,p,a,b,qeq,triple⟩:=members es degree v P hp x q hr
    subst q
    have reach := (presence es v y P hp x).1 (List.mem_map.mpr ⟨_,hr,rfl⟩)
    have make (w : Fin n) (member : w=p ∨ w=a ∨ w=b) : ∃ d : Dart es v,numeric d.val=(y.val,w.val) :=
      ⟨⟨(y,w),(inTriple triple).2 member,reach⟩,rfl⟩
    change z ∈ [p.val,a.val,b.val] at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact make p (by simp)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact make a (by simp)
    rcases List.mem_singleton.mp hz with rfl
    exact make b (by simp)
  · rintro ⟨⟨⟨y,z⟩,mem,reach⟩,rfl⟩
    have hi: y.val∈(output x P).map Prod.fst := (presence es v y P hp x).2 reach
    obtain ⟨q,hr,eq⟩:=List.mem_map.mp hi
    obtain ⟨u,p,a,b,qeq,h⟩:=members es degree v P hp x q hr
    subst q
    have same : u=y := Fin.ext eq
    subst u
    rcases (inTriple h).1 mem with eq|eq|eq <;> subst z <;>
      exact List.mem_flatMap.mpr ⟨_,hr,List.mem_map.mpr ⟨_,by simp,rfl⟩⟩

end
end MostLikelyDelaunay.PlaneEmbeddingDartTable
