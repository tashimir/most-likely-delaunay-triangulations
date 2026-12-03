-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputFaceReach
import MostLikelyDelaunay.BitGridInputWalkFaces
import MostLikelyDelaunay.PlaneEmbeddingIndex
import MostLikelyDelaunay.PlaneEmbeddingFlip
import MostLikelyDelaunay.PlaneEmbeddingHandshake

namespace MostLikelyDelaunay.BitGridInputEmbedding

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingIndex
  PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice
  PlaneEmbeddingOrient PlaneEmbeddingHandshake BitGridInputWalkFaces

variable {n : ℕ}

def rawSlots (es : Edges (Fin n)) (v : Fin n) (P : Component n) (x : Row (n+1))
    (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup) (hp : (blocks es)[v]=some P) :
    Slots (perimeter x P) (chordList es v).length := by
  let ds := perimeter x P
  let lab := label es v
  have data := index_data es v P x degree simple hp
  have unique := (all_chords degree simple hp _ (perimeter_tips x P)).1
  refine ⟨fun j => (positions ds (lab j)).1,fun j => (positions ds (lab j)).2,
    fun i => (data.1 i).2.2,fun i => ⟨lab i,(data.1 i).1,(data.1 i).2.1⟩,?_⟩
  intro k hk
  obtain ⟨i,hit,only⟩ := data.2 k hk
  have iff (j : Fin (chordList es v).length) :
      End (fun a => (positions ds (lab a)).1) (fun a => (positions ds (lab a)).2) k j ↔
        occurs lab ds[k] j := by
    unfold positions End occurs
    have idx : ds.idxOf ds[k]=k := unique.idxOf_getElem k hk
    constructor
    · rintro (eq|eq)
      · left
        exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (eq ▸ (data.1 j).1))
      · right
        exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (eq ▸ (data.1 j).2.1))
    · rintro (h|h)
      · exact Or.inl (by simpa only [←h] using idx.symm)
      · exact Or.inr (by simpa only [←h] using idx.symm)
  exact ⟨i,(iff i).2 hit,fun j h => only j ((iff j).1 h)⟩

theorem face_count (es : Edges (Fin n)) (v : Fin n) (P : Component n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) (hp : (blocks es)[v]=some P) (f : ℕ)
    (euler : (localVertices es v).card + f = (localEdges es v).length+2) :
    f=(chordList es v).length+1 := by
  let x : Row (n+1) := zero _
  have tree := perimeter_length x P
  have count := (rawSlots es v P x degree simple hp).length_eq_twice
  have vert := original_vertices es v P hp
  have deg := handshake es v degree
  omega

theorem solver_of_spherical_faces (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) (P : Component n) (hp : (blocks es)[v]=some P)
    {f : ℕ} (face : Port n → Fin f) (order : FaceOrder face es)
    (euler : (localVertices es v).card+f=(localEdges es v).length+2)
    (met : ∀ j, ∃ e∈chordList es v, face e=j ∨ face e.swap=j) :
    let t := rooted P
    let cs := terminalPairs P es v
    cs.Pairwise (fun e h => alternates t (solve (n+1) (matrix t cs)).val e h=false) := by
  have card := face_count es v P degree simple hp f euler
  subst f
  obtain ⟨x,c,walk⟩ := PlaneEmbeddingFlip.realizes es v degree P hp face order
  let S := rawSlots es v P x degree simple hp
  let ds := perimeter x P
  have matchPos (j) (e : Chord (rooted P)) (hc : chord P (label es v j)=some e) :
      S.a j=position x (rooted P) e.1 ∧ S.b j=position x (rooted P) e.2 := by
    have z := chord_positions P x degree simple hp hc
    exact ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩
  have cover (j) : ∃ d ∈ ds, face d=j := by
    obtain ⟨e,he,h⟩ := met j
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
    let k : Fin (chordList es v).length := ⟨i,hi⟩
    have lab : label es v k=e := eq
    have both := (index_data es v P x degree simple hp).1 k
    rcases h with home|home
    · exact ⟨_,List.mem_of_getElem? both.1,lab ▸ home⟩
    · exact ⟨_,List.mem_of_getElem? both.2.1,lab ▸ home⟩
  have named {e} (he : e∈terminalPairs P es v) :
      ∃ j : Fin (chordList es v).length, chord P (label es v j)=some e := by
    obtain ⟨d,hd,hc⟩ := List.mem_filterMap.mp he
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hd
    refine ⟨⟨i,hi⟩,?_⟩
    change chord P (chordList es v)[i]=some e
    simpa only [eq] using hc
  have sep := derived_pairs_separate P es v simple
  apply compute_rotations _ _ sep
  refine ⟨x,sep.imp_of_mem ?_⟩
  intro e h he hh different
  obtain ⟨i,pi⟩ := named he
  obtain ⟨j,pj⟩ := named hh
  obtain ⟨a,b⟩ := matchPos i e pi
  obtain ⟨d,g⟩ := matchPos j h pj
  obtain ⟨ac,bc,ad,bd⟩ := different
  have inj := position_injective x (rooted P)
  have dis : S.a i≠S.a j ∧ S.b i≠S.a j ∧ S.a i≠S.b j ∧ S.b i≠S.b j := by
    simpa only [a,b,d,g] using And.intro (inj.ne ac) (And.intro (inj.ne bc) (And.intro (inj.ne ad) (inj.ne bd)))
  simpa only [alternates,a,b,d,g] using S.no_xor walk cover i j dis

def Spherical (es : Edges (Fin n)) (v : Fin n) : Prop :=
  ∃ f : ℕ, ∃ face : Port n → Fin f, FaceOrder face es ∧
    (localVertices es v).card+f=(localEdges es v).length+2 ∧
    ∀ j, ∃ d ∈ darts es, key es d.1=key es v ∧ face d=j

def rotation (es : Edges (Fin n)) (v : Fin n) : Option (Component n × Row (n+1)) :=
  ((blocks es)[v]).map fun P => (P,(solve (n+1) (matrix (rooted P) (terminalPairs P es v))).val)

theorem rotation_correct (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, rotation es v=some (P,r) ∧ (blocks es)[v]=some P ∧
      (terminalPairs P es v).Pairwise (fun e h => alternates (rooted P) r e h=false) := by
  obtain ⟨f,face,order,eu,hit⟩ := planar
  obtain ⟨P,hp,_⟩ := from_edges es v degree simple
  have ok := solver_of_spherical_faces es v degree simple P hp face order eu
    (fun j => BitGridInputFaceReach.reach v degree simple order (hit j))
  exact ⟨P,_,by simp [rotation,hp],hp,ok⟩

end MostLikelyDelaunay.BitGridInputEmbedding
