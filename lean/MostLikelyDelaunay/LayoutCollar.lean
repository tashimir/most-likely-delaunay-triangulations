-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.LayoutFaceLabels

namespace MostLikelyDelaunay.LayoutCollar
open LayoutCode LayoutIndex LayoutFaces LayoutTour LayoutLists LayoutFaceLabels
open GridEdgeListProducer WordMachine CompilePair CompileUnary

abbrev Ctx := Query×ℕ
abbrev Table := List (ℕ×List ℕ)

def singleton [Rep α] [Rep β] (p : Op α β) : Op α (List β) := (p.pair (konst [])).comp cons

private def originalRow : Op (Ctx×ℕ) (List ℕ) :=
  let ctx:=fst
  let v:=ctx.R
  let w:=snd
  let seed:=ctx.L.L
  let arc:=w.pair v
  let c:=(seed.pair arc).comp corner
  let successor:=(seed.R.pair arc).comp forward
  let c2:=(seed.pair successor).comp corner
  (w.pair ((c.pair (singleton c2)).comp cons)).comp cons

private def original : Op Ctx (List ℕ) :=
  let neighbours:=(fst.L.R.pair snd).comp ns
  (var.pair neighbours).comp originalRow.flatE

private def arcAt (i : Op Ctx ℕ) : Op Ctx Arc :=
  let ds:=fst.L.R.comp arcs
  let tail:=(i.pair ds).comp drop
  let fallback:=fst.R
  Op.test injectNat (tail.comp LayoutCode.length) (konst 0) fallback (tail.comp (hd (0,0)))

private def cornerRow : Op Ctx (List ℕ) :=
  let ctx:=fst.L
  let p:=arcAt ((snd.pair ctx.L).comp sub)
  let left:=(ctx.R.pair p).comp backward
  let right:=(ctx.R.pair p).comp forward
  let adjacent:=((ctx.pair left).comp corner)
  let hubId:=((ctx.pair p).comp hub)
  let other:=((ctx.pair right).comp corner)
  (p.L.pair ((adjacent.pair ((hubId.pair ((other.pair (singleton p.R)).comp cons)).comp cons)).comp cons)).comp cons

private def faceRow : Op Ctx (List ℕ) :=
  let s:=fst.L
  let p:=arcAt ((snd.pair (s.comp baseHub)).comp sub)
  let walk:=(s.R.pair p).comp cycleB
  (s.pair walk).comp corner.mapE

private def inside (a b : Op Ctx ℕ) : Op Ctx Bool := ((a.add (konst 1)).pair b).comp le
def adj : Op Ctx (List ℕ) := choose (inside snd fst.L.L) original
  (choose (inside snd (fst.L.comp baseHub)) cornerRow faceRow)

private theorem arc_value (i : Op Ctx ℕ) (n : ℕ) (rs : Rotation) (d : Arc) (v : ℕ) :
    (arcAt i).val (((n,rs),d),v)=((arcRows rs)[i.val (((n,rs),d),v)]?).getD d := by
  let k:=i.val (((n,rs),d),v)
  change (if ((arcRows rs).drop k).length=0 then d else ((arcRows rs).drop k).headD (0,0))=((arcRows rs)[k]?).getD d
  rw [←List.head?_drop]
  cases (arcRows rs).drop k <;> rfl

theorem adj_value (n : ℕ) (rs : Rotation) (d : Arc) (v : ℕ) :
    adj.val (((n,rs),d),v)=(collar n rs d).2.1 v := by
  let ds:=arcRows rs
  by_cases h:v<n
  · change (if decide (v+1≤n) then original.val _ else _)=_
    rw [ite_eq_left (show decide (v+1 ≤ n) = true from decide_eq_true (by omega))]
    change (((rs.lookup v).getD []).flatMap (fun w=>[w,corner.val ((n,rs),(w,v)),corner.val ((n,rs),forward.val (rs,(w,v)))]))=_
    simp only [corner_value,collar,h,ite_true,forward_value]
  · change (if decide (v+1≤n) then _ else if decide (v+1≤n+ds.length) then cornerRow.val _ else faceRow.val _)=_
    rw [ite_eq_right (show ¬decide (v+1 ≤ n) = true by simp only [decide_eq_true_eq];omega)]
    by_cases h2:v<n+ds.length
    · rw [ite_eq_left (show decide (v+1 ≤ n+ds.length) = true from decide_eq_true (by omega))]
      let pick : Op Ctx ℕ := (snd.pair fst.L.L).comp sub
      let p := (arcAt pick).val (((n,rs),d),v)
      change [p.1,corner.val ((n,rs),backward.val (rs,p)),hub.val ((n,rs),p),
        corner.val ((n,rs),forward.val (rs,p)),p.2]=_
      have pp : p=((arcRows rs)[v-n]?).getD d := arc_value pick n rs d v
      rw [pp]
      simp only [corner_value,hub_value,forward_value,backward_value,collar,h,h2,ite_true,ite_false,ds,faceId]
    · rw [ite_eq_right (show ¬decide (v+1 ≤ n+ds.length) = true by simp only [decide_eq_true_eq];omega)]
      change (cycleB.val (rs,(arcAt _).val (((n,rs),d),v))).map (fun p=>corner.val ((n,rs),p))=_
      rw [cycle_backward,arc_value]
      simp only [corner_value,collar,h,h2,ite_false,ds]
      rfl

def rows : Op Query Table :=
  let vs:=fst.comp active
  let row : Op Ctx (ℕ×List ℕ) := snd.pair adj
  (var.pair vs).comp row.mapE

def produce : Op Query (List ℕ × Table × ℕ) := (fst.comp active).pair (rows.pair corner)

def machine := produce.tm

theorem produce_value (n : ℕ) (rs : Rotation) (d : Arc) :
    let c:=collar n rs d
    produce.val ((n,rs),d)=(c.1,c.1.map (fun v=>(v,c.2.1 v)),c.2.2) := by
  change (active.val (n,rs),(active.val (n,rs)).map (fun v=>(v,adj.val (((n,rs),d),v))),corner.val ((n,rs),d))=_
  rw [active_value]
  simp only [adj_value,corner_value]
  rfl

theorem exact_collar (n : ℕ) (rs : Rotation) (d : Arc) :
    let c:=collar n rs d
    (execute machine (enc ((n,rs),d)) []).val=enc (c.1,c.1.map (fun v=>(v,c.2.1 v)),c.2.2) := by
  exact (produce.run _).trans (congrArg enc (produce_value n rs d))

theorem lookup_rows (vs : List ℕ) (R : ℕ→List ℕ) (v : ℕ) (mem : v∈vs) :
    ((vs.map (fun w=>(w,R w))).lookup v).getD []=R v := by
  induction vs with
  | nil=>simp at mem
  | cons a xs ih=>
    by_cases eq:v=a
    · subst a;simp
    · have tail : v∈xs := (List.mem_cons.mp mem).resolve_left eq
      have bit : (v == a)=false := beq_eq_false_iff_ne.mpr eq
      simpa [List.lookup_cons,bit] using ih tail

theorem bit_polynomial : ∃ C k : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^k := by
  obtain ⟨C,k,time⟩:=WordMachine.cost machine
  exact ⟨C,k,fun w=>by simpa using time w []⟩

end MostLikelyDelaunay.LayoutCollar
