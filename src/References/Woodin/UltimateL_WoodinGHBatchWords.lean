import UltimateL_WoodinGHScheduledDigits

/-! The complete word of scheduled labels is compatible with
restriction of correct assignments. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {b : M.Domain}

set_predicate GhBatchWord / ghBatchWord_m (ω P Q e N κ F p l A a b) in M using Z, Z.1 :=
  ⟪Fn0_d(l,p,b) ∧ ∀ i y, rd_entry0_sat_l(i,y,b) ↔ i ∈ l ∧ GhScheduled(ω,P,Q,e,N,κ,F,A,a,i,y)⟫

include wk pair inj schedule index tab alpha in
theorem gh_batch_word (lw : M.MemberSubset l ω) (af : Fn0_d A κ a) :
    ∃ b, Fn0_d l p b ∧ ∀ i y, Rd_entry_d i y b ↔ M.mem i l ∧ GhScheduled Z ω P Q e N κ F A a i y := by
  obtainₛ (point) b,bf,read := ⟪i ∈ l ↦ y ∈ p | GhScheduled(ω,P,Q,e,N,κ,F,A,a,i,y)⟫ using J
  case value =>
    intro i il
    obtain ⟨t,it⟩ := schedule.1 i (lw i il)
    obtain ⟨k,kw,_,tf⟩ := schedule.2.2.1 i t it
    obtain ⟨U,_,tu⟩ := tab.2.1 t ((index t).mpr ⟨k,kw,fn0_function_l K tf⟩)
    obtain ⟨y,yp,h⟩ := gh_scheduled_exists Z wk pair inj alpha af it kw tf tu
    exact ⟨y,yp,h,fun _ => gh_scheduled_unique Z schedule tab alpha h⟩
  exact ⟨b,fn0_of_function_l K bf,read⟩

theorem gh_batch_unique {u : M.Domain} (left : GhBatchWord Z ω P Q e N κ F p l A a b)
    (right : GhBatchWord Z ω P Q e N κ F p l A a u) : b = u :=
  (fn0_function_l K left.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K right.1).1.1
    (fun i y => (left.2 i y).trans (right.2 i y).symm)

variable (hw : M.IsOmega ω)
include inj schedule hw in
theorem gh_batch_restrict {m D d u : M.Domain}
    (enc : GhBatchWord Z ω P Q e N κ F p l A a b)
    (ml : M.MemberSubset m l) (om : M.IsOrdinal m)
    (same : ∀ i, M.mem i m → ∀ v, Fn0_d i B v → (M.mem v A ↔ M.mem v D))
    (values : ∀ v, M.mem v D → ∀ r, Rd_entry_d v r a ↔ Rd_entry_d v r d)
    (small : GhBatchWord Z ω P Q e N κ F p m D d u) : M.MemberSubset u b := by
  intro c cu
  obtain ⟨i,hi,y,_,cy⟩ := small.1.1 c cu
  obtain ⟨_,w,n,U,f,iw,wf,wu,pad,h⟩ := (small.2 i y).mp ⟨c,cy,cu⟩
  obtain ⟨j,nw,ji,jf⟩ := schedule.2.2.1 _ _ iw
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K wf).2.1 (fn0_function_l K jf).2.1
  have nm : M.mem n m := by
    rcases KP.ordinal_trichotomy_l K (om.mem hi) ((hw.isOrdinal K).mem nw) with eq|lt|lt
    · exact eq ▸ hi
    · exact (KP.mem_irrefl_d K i (ji i lt)).elim
    · exact om.transitive i hi n lt
  have pf : GhPackedPad Z ω n P Q e w A a f := by
    intro v vf r
    rw [pad v vf r]
    have transfer q t (qf : Fn0_d n Q q) (rec' : Fseq_recode_d J e q t) :
        ((M.mem t D ∧ Rd_entry_d t r d) ∨ (¬ M.mem t D ∧ r = ω)) ↔
        ((M.mem t A ∧ Rd_entry_d t r a) ∨ (¬ M.mem t A ∧ r = ω)) := by
      rw [same n nm t (fn0_of_function_l K (rec'.function_l J Z inj.1 (fn0_function_l K qf)))]
      exact or_congr (and_congr_right (fun td => (values t td r).symm)) Iff.rfl
    exact ⟨fun ⟨q,t,qf,z,k,v⟩ => ⟨q,t,qf,z,k,(transfer q t qf k).mp v⟩,
      fun ⟨q,t,qf,z,k,v⟩ => ⟨q,t,qf,z,k,(transfer q t qf k).mpr v⟩⟩
  obtain ⟨d',dy,db⟩ := (enc.2 i y).mpr ⟨ml i hi,w,n,U,f,iw,wf,wu,pf,h⟩
  exact kpair_unique_l M Z.1 dy cy ▸ db

set_predicate GhBatch / ghBatch_m (ω P Q e N κ F p l A X f) in M using Z, Z.1 :=
  ⟪∀ d, d ∈ f ↔ ∃ a ∈ X, ∃ t, kpair0_sat_l(d,a,t) ∧ GhBatchWord(ω,P,Q,e,N,κ,F,p,l,A,a,t)⟫

include Z in
theorem gh_batch_read {X f : M.Domain} (code : GhBatch Z ω P Q e N κ F p l A X f) :
    Rd_entry_d a t f ↔ M.mem a X ∧ GhBatchWord Z ω P Q e N κ F p l A a t := by
  constructor
  · rintro ⟨d,dt,df⟩
    obtain ⟨b,bx,u,du,h⟩ := (code d).mp df
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dt du
    exact ⟨bx,h⟩
  · rintro ⟨ax,h⟩
    obtain ⟨d,dt⟩ := J.total a t
    exact ⟨d,dt,(code d).mpr ⟨a,ax,t,dt,h⟩⟩

include wk pair inj schedule index tab alpha in
theorem gh_batch {X Y R : M.Domain} (lw : M.MemberSubset l ω) (src : GhCorrectSpace (M := M) ω κ A R X)
    (target : Rq_words_d l p Y) :
    ∃ f, Fn0_d X Y f ∧ GhBatch Z ω P Q e N κ F p l A X f := by
  obtainₛ (point) f,ff,read := ⟪a ∈ X ↦ t ∈ Y | GhBatchWord(ω,P,Q,e,N,κ,F,p,l,A,a,t)⟫ using J
  case value =>
    intro a ax
    obtain ⟨t,tf,h⟩ := gh_batch_word Z wk pair inj schedule index tab alpha lw ((src a).mp ax).1
    exact ⟨t,(target t).mpr tf,⟨tf,h⟩,fun _ => gh_batch_unique Z ⟨tf,h⟩⟩
  refine ⟨f,fn0_of_function_l K ff,fun d => ⟨?_,?_⟩⟩
  · intro df
    obtain ⟨a,ax,t,_,dt⟩ := (fn0_of_function_l K ff).1 d df
    exact ⟨a,ax,t,dt,((read a t).mp ⟨d,dt,df⟩).2⟩
  · rintro ⟨a,ax,t,dt,h⟩
    obtain ⟨e,et,ef⟩ := (read a t).mpr ⟨ax,h⟩
    exact kpair_unique_l M Z.1 et dt ▸ ef


#print axioms gh_batch_word
#print axioms gh_batch_unique
#print axioms gh_batch_restrict
#print axioms gh_batch_read
#print axioms gh_batch
end UltimateL.Intro.RankMarker
