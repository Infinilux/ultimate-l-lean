import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Boolean.CompleteHom
import YesMetaZFC.Model.Forcing.Truth.Definability

/-! A point of the *outer* sample gives a ground-generic ultrafilter on
a pointwise representation with exact unions for ground-indexed subfamilies.
An ordinary complete Boolean algebra represented only by finite Boolean
set operations would not suffice. The proof meets ground dense sets,
including those dense only below the prescribed starting condition. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project BooleanZF InnerModel
variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
universe u
variable {X : Type u} {B O : N.Domain} (atPoint : N.Domain → X → Prop)

structure GhTraceSetField (W : N.Models ZF) (B O : N.Domain) (atPoint : N.Domain → X → Prop) : Prop where
  le : ∀ {a b}, N.mem a B → N.mem b B → (N.PairMember (kp_pair_l (ZF.modelsKP W)) a b O ↔ ∀ x, atPoint a x → atPoint b x)
  ext : ∀ {a b}, N.mem a B → N.mem b B → (∀ x, atPoint a x ↔ atPoint b x) → a = b
  neg : ∀ a, N.mem a B → ∃ b, N.mem b B ∧ ∀ x, atPoint b x ↔ ¬ atPoint a x
  unions : ∀ D, N.MemberSubset D B → ∃ b, N.mem b B ∧ ∀ x, atPoint b x ↔ ∃ a, N.mem a D ∧ atPoint a x

private theorem point_union_pair (f : GhTraceSetField W B O atPoint) {a b} (ha : N.mem a B) (hb : N.mem b B) :
    ∃ d, N.mem d B ∧ ∀ x, atPoint d x ↔ atPoint a x ∨ atPoint b x := by
  obtainₛ U,ur := ⟪{a,b}⟫
  obtain ⟨d,db,rd⟩ := f.unions U (fun q qu => ((ur q).mp qu).elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb))
  refine ⟨d,db,fun x => (rd x).trans ⟨?_,?_⟩⟩
  · rintro ⟨q,qu,h⟩
    exact ((ur q).mp qu).elim (fun eq => .inl (eq ▸ h)) (fun eq => .inr (eq ▸ h))
  · rintro (h | h)
    · exact ⟨a,(ur a).mpr (.inl rfl),h⟩
    · exact ⟨b,(ur b).mpr (.inr rfl),h⟩

private theorem point_inter (f : GhTraceSetField W B O atPoint) {a b} (ha : N.mem a B) (hb : N.mem b B) :
    ∃ d, N.mem d B ∧ ∀ x, atPoint d x ↔ atPoint a x ∧ atPoint b x := by
  classical
  obtain ⟨u,ub,ur⟩ := f.neg a ha
  obtain ⟨v,vb,vr⟩ := f.neg b hb
  obtain ⟨n,nb,nr⟩ := point_union_pair W atPoint f ub vb
  obtain ⟨d,db,dr⟩ := f.neg n nb
  exact ⟨d,db,fun x => by
    rw [dr,nr,ur,vr]
    by_cases h : atPoint a x <;> by_cases k : atPoint b x <;> simp [h,k]⟩

private theorem meet_of_inter (f : GhTraceSetField W B O atPoint) {a b c}
    (ha : N.mem a B) (hb : N.mem b B) (hc : N.mem c B)
    (eq : ∀ x, atPoint c x ↔ atPoint a x ∧ atPoint b x) : Meet_d I B O a b c := by
  refine ⟨hc,fun d hd => ?_⟩
  rw [f.le hd hc,f.le hd ha,f.le hd hb]
  exact ⟨fun h => ⟨fun x k => ((eq x).mp (h x k)).1,fun x k => ((eq x).mp (h x k)).2⟩,
    fun h x k => (eq x).mpr ⟨h.1 x k,h.2 x k⟩⟩

private theorem trace_order (f : GhTraceSetField W B O atPoint) : Order_d I B O :=
  ⟨fun _ ha => (f.le ha ha).mpr fun _ h => h,
   fun _ _ _ ha hb hc ab bc => (f.le ha hc).mpr fun x h =>
     (f.le hb hc).mp bc x ((f.le ha hb).mp ab x h),
   fun _ _ ha hb ab ba => f.ext ha hb fun x => ⟨(f.le ha hb).mp ab x,(f.le hb ha).mp ba x⟩⟩

private theorem inter_of_meet (f : GhTraceSetField W B O atPoint) {a b c}
    (ha : N.mem a B) (hb : N.mem b B) (m : Meet_d I B O a b c) :
    ∀ x, atPoint c x ↔ atPoint a x ∧ atPoint b x := by
  obtain ⟨d,hd,read⟩ := point_inter W atPoint f ha hb
  have eq := Meet_d.unique_l I (trace_order W atPoint f) m (meet_of_inter W atPoint f ha hb hd read)
  exact eq.symm ▸ read

private theorem trace_imp (f : GhTraceSetField W B O atPoint) {a b}
    (ha : N.mem a B) (hb : N.mem b B) :
    ∃ c, Imp_d I B O a b c ∧ ∀ x, atPoint c x ↔ (atPoint a x → atPoint b x) := by
  classical
  obtain ⟨n,nb,nr⟩ := f.neg a ha
  obtain ⟨c,cb,cr⟩ := point_union_pair W atPoint f nb hb
  have sem x : atPoint c x ↔ (atPoint a x → atPoint b x) := by
    rw [cr,nr]
    by_cases h : atPoint a x <;> simp [h]
  refine ⟨c,⟨cb,fun d hd => ?_⟩,sem⟩
  constructor
  · intro dc m meet
    have read := inter_of_meet W atPoint f hd ha meet
    apply (f.le meet.1 hb).mpr
    intro x mx
    obtain ⟨dx,ax⟩ := (read x).mp mx
    exact (sem x).mp ((f.le hd cb).mp dc x dx) ax
  · intro all
    obtain ⟨m,hm,read⟩ := point_inter W atPoint f hd ha
    have mb := all m (meet_of_inter W atPoint f hd ha hm read)
    exact (f.le hd cb).mpr fun x dx => (sem x).mpr fun ax => (f.le hm hb).mp mb x ((read x).mpr ⟨dx,ax⟩)

/-- The complete Boolean algebra and every point-generic are on the same
literal carrier and have the same least condition; no HOD genericity
criterion is postulated. -/
theorem gh_woodin_cba_generic_of_trace_field (f : GhTraceSetField W B O atPoint) :
    ∃ z, Cba_d I B O z ∧ (∀ x, ¬atPoint z x) ∧
      ∀ x : X, Generic_d N B O z (fun a => N.mem a B ∧ atPoint a x) := by
  classical
  obtain ⟨E,empty⟩ := KP.exists_empty (ZF.modelsKP W)
  obtain ⟨z,zb,zr⟩ := f.unions E (fun a h => (empty a h).elim)
  have no x : ¬atPoint z x := fun yes => ((zr x).mp yes).elim fun a h => empty a h.1
  have ord := trace_order W atPoint f
  have bot a (ha : N.mem a B) := (f.le zb ha).mpr (fun x h => (no x h).elim)
  have ba : Boolean_d I B O z := by
    refine ⟨ord,zb,bot,?_,?_,?_⟩
    · intro a b ha hb
      obtain ⟨c,cb,read⟩ := point_inter W atPoint f ha hb
      exact ⟨c,meet_of_inter W atPoint f ha hb cb read⟩
    · intro a b ha hb
      obtain ⟨c,imp,_⟩ := trace_imp W atPoint f ha hb
      exact ⟨c,imp⟩
    · intro a b c ha ab bc
      obtain ⟨b',ab',rb⟩ := trace_imp W atPoint f ha zb
      obtain ⟨c',bc',rc⟩ := trace_imp W atPoint f ab.1 zb
      have eq₁ := Imp_d.unique_l I ord ab ab'
      have eq₂ := Imp_d.unique_l I ord bc bc'
      subst b'; subst c'
      apply f.ext bc.1 ha
      intro x
      rw [rc,rb]
      by_cases h : atPoint a x <;> simp [h,no x]
  have algebra : Cba_d I B O z := by
    refine ⟨ba,fun D sub => ?_⟩
    obtain ⟨b,bb,br⟩ := f.unions D sub
    exact ⟨b,bb,fun a ad => (f.le (sub a ad) bb).mpr (fun x h => (br x).mpr ⟨a,ad,h⟩),
      fun c cb upper => (f.le bb cb).mpr (fun x h =>
        ((br x).mp h).elim fun a p => (f.le (sub a p.1) cb).mp (upper a p.1) x p.2)⟩
  refine ⟨z,algebra,no,fun x => ?_⟩
  have proper a (ax : atPoint a x) : a ≠ z := fun eq => no x (eq ▸ ax)
  obtain ⟨top,tb,tr⟩ := f.neg z zb
  refine ⟨fun a ha => ⟨ha.1,proper a ha.2⟩,⟨top,tb,(tr x).mpr (no x)⟩,
    fun a b ha hb ab => ⟨hb,(f.le ha.1 hb).mp ab x ha.2⟩,?_,?_⟩
  · intro a b ha hb
    obtain ⟨c,hc,read⟩ := point_inter W atPoint f ha.1 hb.1
    exact ⟨c,⟨hc,(read x).mpr ⟨ha.2,hb.2⟩⟩,(f.le hc ha.1).mpr fun t h => ((read t).mp h).1,
      (f.le hc hb.1).mpr fun t h => ((read t).mp h).2⟩
  · intro p hp D dense
    apply Classical.byContradiction
    intro miss
    obtainₛ D₀,ds := ⟪a ∈ B | a ∈ D⟫
    obtain ⟨s,sb,sr⟩ := f.unions D₀ (fun a h => ((ds a).mp h).1)
    have nx : ¬ atPoint s x := fun h => ((sr x).mp h).elim fun a yes =>
      miss ⟨a,⟨((ds a).mp yes.1).1,yes.2⟩,((ds a).mp yes.1).2⟩
    obtain ⟨n,nb,nr⟩ := f.neg s sb
    obtain ⟨c,cb,cr⟩ := point_inter W atPoint f hp.1 nb
    have cx := (cr x).mpr ⟨hp.2,(nr x).mpr nx⟩
    have cp := (f.le cb hp.1).mpr (fun y cy => ((cr y).mp cy).1)
    obtain ⟨q,⟨qb,qn,qc⟩,qd⟩ := dense c ⟨cb,proper c cx,cp⟩
    apply qn
    apply f.ext qb zb
    intro y
    constructor
    · intro qy
      have cy := (f.le qb cb).mp qc y qy
      exact ((nr y).mp ((cr y).mp cy).2 ((sr y).mpr ⟨q,(ds q).mpr ⟨qb,qd⟩,qy⟩)).elim
    · intro zy
      exact (no y zy).elim

#print axioms gh_woodin_cba_generic_of_trace_field
end UltimateL.Intro.RankMarker
