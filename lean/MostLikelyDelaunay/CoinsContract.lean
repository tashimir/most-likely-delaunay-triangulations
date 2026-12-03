-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.CoinsObservable
import MostLikelyDelaunay.TMCall

namespace MostLikelyDelaunay.CoinsContract
open WordMachine TMTable CoinsTrim CoinsObservable StackTape TMCall

theorem SameTape_symm {s t : Tape} (h : SameTape s t) : SameTape t s :=
  ⟨fun i=>(h.left i).symm,h.head.symm,fun i=>(h.right i).symm⟩

theorem SameTape_trans {s t u : Tape} (h : SameTape s t) (i : SameTape t u) : SameTape s u :=
  ⟨fun j=>(h.left j).trans (i.left j),h.head.trans i.head,fun j=>(h.right j).trans (i.right j)⟩

private theorem tail_peek (a : List Cell) (i : ℕ) : peek a.tail i=peek a (i+1) := by cases a <;> rfl

private theorem headcells {s t : Tape} (h : SameTape s t) : sameCells (s.head::s.right) (t.head::t.right) := by
  rintro (_|i);exact h.head;exact h.right i

private theorem of_blank {l : List Cell} (h : blank l) : sameCells l [] := by
  intro i
  induction l generalizing i with
  | nil=>rfl
  | cons a l ih=>
    cases i with
    | zero=>exact h a List.mem_cons_self
    | succ i=>exact ih (fun z hz=>h z (List.mem_cons_of_mem a hz)) i

private theorem blank_of {l : List Cell} (h : sameCells l []) : blank l := by
  induction l with
  | nil=>simp [blank]
  | cons a l ih=>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h 0
    · exact ih (fun i=>h (i+1)) z hz

private theorem tail_eq {xs ys : List Cell} (h : sameCells xs ys) :
    sameCells xs.tail ys.tail := fun i=>by rw [tail_peek,tail_peek,h]

private theorem absorb (xs : Word) (tr : List Cell) (h : blank tr) :
    sameCells (xs.map some++tr) (xs.map some) := by
  induction xs with
  | nil=>exact of_blank h
  | cons a xs ih=>rintro (_|i);exact rfl;exact ih i

private theorem stream_rep (t : Tape) (xs : Word) (h : Represents t xs) :
    sameCells (t.head::t.right) (xs.map some) := by
  obtain ⟨_,trail,ok,eq⟩:=h
  rw [eq];exact absorb xs trail ok

theorem represents_same (t : Tape) (xs : Word) (h : Represents t xs) : SameTape t (Tape.load xs) := by
  have a:=stream_rep _ _ h
  have b:=stream_rep _ _ (load_rep xs)
  have both : sameCells (t.head::t.right) ((Tape.load xs).head::(Tape.load xs).right) :=
    fun i=>(a i).trans (b i).symm
  have left:=of_blank h.1
  constructor
  · cases xs <;> exact left
  · exact both 0
  · exact tail_eq both

private theorem decompose (xs : Word) {data : List Cell} (h : sameCells data (xs.map some)) :
    ∃ tr,blank tr ∧ data=xs.map some++tr := by
  induction xs generalizing data with
  | nil=>exact ⟨data,blank_of h,rfl⟩
  | cons a xs ih=>
    cases data with
    | nil=>have bad : (none:Cell)=some a:=h 0;contradiction
    | cons b data=>
      obtain ⟨tr,btr,eq⟩:=ih (fun i=>h (i+1))
      have same : b=some a:=h 0
      exact ⟨tr,btr,by simp only [List.map_cons,List.cons_append,same,eq]⟩

theorem same_represents {s t : Tape} (h : SameTape s t) {xs : Word} (p : Represents s xs) : Represents t xs := by
  have A:=of_blank p.1
  have left:=blank_of (fun i=>(h.left i).symm.trans (A i))
  exact ⟨left,decompose xs (fun i=>((headcells h) i).symm.trans (stream_rep s xs p i))⟩

private theorem key_eq {s} {a b : Config s} (h : SameConfig a b) : key a=key b := by
  simp only [key,h.state,h.input.head,h.seed.head,h.work.head]

theorem follow {s} {g : Control s} {n a z} (run : Runs g n a z)
    {b : Config s} (equiv : SameConfig a b) : ∃ w,Runs g n b w ∧ SameConfig z w := by
  induction run generalizing b with
  | done=>exact ⟨b,.done b,equiv⟩
  | more h run ih=>
    rename_i n a a' z
    have eq:=key_eq equiv
    cases hh:g (key a) with
    | none=>simp [step,hh] at h
    | some row=>
      have hb : g (key b)=some row := eq ▸ hh
      simp only [step,hh,Option.map_some,Option.some.injEq] at h
      subst a'
      have one : SameConfig (a.next (pack (key a) row)) (b.next (pack (key b) row)) :=
        (eq ▸ equiv.next (pack (key a) row))
      obtain ⟨w,rest,fin⟩:=ih one
      exact ⟨w,.more (by simp only [step,hb,Option.map_some]) rest,fin⟩

def routine : Routine := ⟨3,CoinsTrim.program⟩

theorem exact_contract (x keep extra out : Word) :
    Contract routine (2*(keep.length+extra.length)+2)
      ⟨x,keep++extra,List.replicate keep.length true,out⟩ ⟨x,keep,[],out⟩ := by
  intro c st t
  obtain ⟨hx,hr,hw,ho⟩:=t
  have r : fromRight [] ((keep++extra).map some)=Tape.load (keep++extra) := by
    generalize keep++extra=w;cases w <;> rfl
  have w : fromRight [] (List.replicate keep.length (some true))=Tape.load (List.replicate keep.length true) := by
    generalize keep.length=n;cases n with
    | zero=>rfl
    | succ n=>simp [List.replicate_succ,fromRight,Tape.load]
  have run:=CoinsTrim.cut c.x out keep extra
  have src : SameConfig
      (forward 0 c.x out [] ((keep++extra).map some) [] (List.replicate keep.length (some true))) c := by
    refine ⟨st.symm,same_refl _,?_,?_,ho.symm⟩
    · change SameTape (fromRight _ _) _;rw [r];exact SameTape_symm (represents_same _ _ hr)
    · change SameTape (fromRight _ _) _;rw [w];exact SameTape_symm (represents_same _ _ hw)
  obtain ⟨z,actual,rest⟩:=follow run src
  refine ⟨z,actual,?_,same_represents rest.input hx,?_,?_,rest.output.symm⟩
  · have halt : z.state=3:=rest.state.symm
    simp only [routine,CoinsTrim.program,key,halt]
    rfl
  · exact same_represents (SameTape_trans (SameTape_symm (erased_is_blank keep _)) rest.seed) (load_rep _)
  · exact same_represents (SameTape_trans (SameTape_symm (erased_is_blank [] (keep.length+extra.length+1))) rest.work) (load_rep _)

end MostLikelyDelaunay.CoinsContract
