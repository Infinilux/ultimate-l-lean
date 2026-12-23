import UltimateL_WoodinGHReadyLeastUniform
import YesMetaZFC.SetTheory.CumulativeRelativeClosure

/-! Relative rank certificates are not upward absolute.  The exact
condition on a larger carrier is closure at the old X, not arbitrary
powerset closure of the smaller model. The same history works throughout
the intervening Jensen layers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhRankClosed (U X : M.Domain) : Prop :=
  ∀ A, M.mem A X → ∀ t, M.mem t U → M.MemberSubset t A → M.mem t X

theorem gh_rank_persists_iff {T U α X : M.Domain}
    (tr : M.TransitiveSet T) (ur : M.TransitiveSet U)
    (tu : M.MemberSubset T U) (xt : M.mem X T) (rank : Vr_d T α X) :
    Vr_d U α X ↔ GhRankClosed (M := M) U X := by
  refine ⟨fun hu A ax t ht sub => hu.subset_mem_l ur (tu X xt) ax ht sub, ?_⟩
  intro closed
  obtain ⟨B,F,bt,ft,cert⟩ := rank
  have fn := (cert X xt).2.1
  have range {δ A} (eq : Rd_entry_d δ A F) : M.mem A X :=
    ((cert A (tr B bt A (fn.bound_l eq).2)).2.2.2).mpr
      ⟨δ,(fn.bound_l eq).1,A,(fn.bound_l eq).2,eq,fun _ h => h⟩
  have step {δ A} (at' : M.mem A T)
      (law : ∀ t, M.mem t T → Vc_step_d δ B F A t) (t) (ht : M.mem t U) :
      Vc_step_d δ B F A t := by
    refine ⟨fun ta => (law t (tr A at' t ta)).mp ta, ?_⟩
    rintro ⟨γ,hγ,Y,hy,eq,sub⟩
    have tx := closed Y (range eq) t ht sub
    exact (law t (tr X xt t tx)).mpr ⟨γ,hγ,Y,hy,eq,sub⟩
  refine ⟨B,F,tu B bt,tu F ft,fun t ht =>
    ⟨(cert X xt).1,fn,?_,step xt (fun z h => (cert z h).2.2.2) t ht⟩⟩
  intro δ hδ A ha eq
  exact step (tr B bt A ha) (fun z h => (cert z h).2.2.1 δ hδ A ha eq) t ht

theorem gh_rank_between {T Y U α X : M.Domain}
    (tr : M.TransitiveSet T) (yr : M.TransitiveSet Y) (ur : M.TransitiveSet U)
    (ty : M.MemberSubset T Y) (yu : M.MemberSubset Y U)
    (xt : M.mem X T) (rank : Vr_d T α X) (top : Vr_d U α X) : Vr_d Y α X :=
  (gh_rank_persists_iff tr yr ty xt rank).mpr
    (fun _ ax t ht sub => top.subset_mem_l ur (yu X (ty X xt)) ax (yu t ht) sub)

theorem gh_rank_closed_of_actual {U α X : M.Domain}
    (rank : V_d J α X) : GhRankClosed (M := M) U X := by
  intro A ax t _ sub
  obtain ⟨β,W,bα,hw,aw⟩ := (ZF.v_unfold_l J Z rank A).mp ax
  exact (ZF.v_unfold_l J Z rank t).mpr ⟨β,W,bα,hw,fun y hy => aw y (sub y hy)⟩

include Z in
theorem gh_limit_early_support {κ S U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (top : Ja_d (M := M) S κ U) (x : M.Domain) (xu : M.mem x U) :
    ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → M.mem x T := by
  obtain ⟨b,bκ,V,vb,xv⟩ := (ja_limit_l S (ZF.models_kpi_l Z) lim top.2 x).mp xu
  exact ⟨b,bκ,fun _ _ _ sub t => ja_mono_l S (ZF.models_kpi_l Z) sub vb t.2 x xv⟩

include Z in
theorem gh_limit_early_support_two {κ S U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (_top : Ja_d (M := M) S κ U) {P Q : M.Domain → Prop}
    (p : ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → P T)
    (q : ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → Q T) :
    ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → P T ∧ Q T := by
  obtain ⟨a,ak,ap⟩ := p
  obtain ⟨b,bk,bq⟩ := q
  rcases KP.ordinal_trichotomy_l K (lim.1.mem ak) (lim.1.mem bk) with e|ab|ba
  · subst b
    exact ⟨a,ak,fun c T h inc l => ⟨ap c T h inc l,bq c T h inc l⟩⟩
  · exact ⟨b,bk,fun c T h inc l =>
      ⟨ap c T h (fun y hy => inc y ((lim.1.mem bk).transitive a ab y hy)) l,bq c T h inc l⟩⟩
  exact ⟨a,ak,fun c T h inc l =>
    ⟨ap c T h inc l,bq c T h (fun y hy => inc y ((lim.1.mem ak).transitive b ba y hy)) l⟩⟩

include Z in
theorem gh_limit_rank_tail {κ S U α X : M.Domain} (lim : M.IsLimitOrdinal κ)
    (top : Ja_d (M := M) S κ U) (xu : M.mem X U) (rank : Vr_d U α X) :
    ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → M.mem X T ∧ Vr_d T α X := by
  obtain ⟨B,F,bu,fu,cert⟩ := rank
  obtain ⟨b,bk,persist⟩ := gh_limit_early_support_two Z lim top
    (P := fun T => M.mem X T) (Q := fun T => M.mem B T ∧ M.mem F T)
    (gh_limit_early_support Z lim top X xu)
    (gh_limit_early_support_two Z lim top (P := fun T => M.mem B T) (Q := fun T => M.mem F T)
      (gh_limit_early_support Z lim top B bu) (gh_limit_early_support Z lim top F fu))
  refine ⟨b,bk,fun c T ck inc l => ?_⟩
  obtain ⟨xt,bt,ft⟩ := persist c T ck inc l
  have tu := ja_mono_l S (ZF.models_kpi_l Z) (lim.1.transitive c ck) l.2 top.2
  exact ⟨xt,B,F,bt,ft,fun t h => cert t (tu t h)⟩

#print axioms gh_rank_persists_iff
#print axioms gh_rank_between
#print axioms gh_rank_closed_of_actual
#print axioms gh_limit_rank_tail
end UltimateL.Intro.RankMarker
