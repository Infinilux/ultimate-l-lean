import ColumnLCFDHODSelect

/-! Closing the finite strategic budget under ordinal definability of the
parameter. In particular one may keep the canonical selector rather
than the entire response, without losing an additional round. -/
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def Good (n : Nat) (S w d T p : M.Domain) : Prop :=
  ¬ (vp_ambient_failure_at n).denote
    (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p

private theorem failure_free {n : Nat} (S w d T p : M.Domain) (a b : FreeVarId→M.Domain) :
    (vp_ambient_failure_at n).denote (⟨fun i=>[S,w,d,T].get i,a⟩ : Env M 4) p ↔
    (vp_ambient_failure_at n).denote (⟨fun i=>[S,w,d,T].get i,b⟩ : Env M 4) p := by
  rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
  exact Formula.closed_env_l (vp_ambient_failure_at n).code.erase (vp_ambient_failure_at n).code.closed rfl

/- Badness propagates to any stronger OD parameter; dualize for goodness.
The induction pairs each actual response F with both parameters. -/
include Z in
theorem failure_of_ob (n : Nat) :
    ∀ S w d T p q : M.Domain,Ob_d p q →
      (vp_ambient_failure_at n).denote (⟨fun i=>[S,w,d,T].get i,fun _=>q⟩ : Env M 4) q →
      (vp_ambient_failure_at n).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
  induction n with
  | zero =>
    intro S w d T p q _ bad
    exact (vp_ambient_failure_zero_false S w d T q (fun _=>q) bad).elim
  | succ n ih =>
    intro S w d T p q qo bad
    obtain ⟨A,sub,ao,ab⟩ := (vp_ambient_failure_step_read Z (vp_ambient_failure_at n)
      S w d T q (fun _=>q)).mp bad
    apply (vp_ambient_failure_step_read Z (vp_ambient_failure_at n) S w d T p (fun _=>p)).mpr
    refine ⟨A,sub,ob_trans_l Z qo ao,?_⟩
    intro F p' resp loc pp free
    obtain ⟨q',qp⟩ := I.total q F
    have pold := (ordered_pair_ob Z pp).1
    have fold := (ordered_pair_ob Z pp).2
    have oq : Ob_d p' q' := ob_pair_l Z p' (ob_trans_l Z pold qo) fold qp
    have next := ih S w d T p' q' oq (ab F q' resp loc qp (fun _=>q'))
    exact (failure_free S w d T p' (fun _=>p') free).mp next

include Z in
theorem good_of_ob {n : Nat} {S w d T p q : M.Domain}
    (good : Good n S w d T p) (o : Ob_d p q) : Good n S w d T q :=
  fun bad=>good (failure_of_ob Z n S w d T p q o bad)

include Z in
theorem selector_retains_good {n : Nat} {S w d T p F p' G : M.Domain}
    (pp : KPair_d M p' p F) (good : Good n S w d T p') (go : Ob_d p' G) :
    ∃pG,KPair_d M pG p G ∧ Good n S w d T pG := by
  obtain ⟨pG,pair⟩ := I.total p G
  exact ⟨pG,pair,good_of_ob Z good (ob_pair_l Z p' (ordered_pair_ob Z pp).1 go pair)⟩

#print axioms failure_of_ob
#print axioms good_of_ob
#print axioms selector_retains_good
end UltimateL.RouteCol.LCFD
