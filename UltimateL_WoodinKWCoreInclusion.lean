import UltimateL_CommonOuter
import UltimateL_WoodinKWCoreGenerator
import UltimateL_WoodinKWNestedMatch

/-! Pointclass inclusion, not merely a single replay of one witness.
Use the same small HOD parameter Y for all the old sets, but evaluate
the pointclass test in each old set's own Jensen universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {N : Structure.{0}} (W : N.Models ZF)

set_option maxHeartbeats 1500000
include W in
theorem gh_kw_rel_sentence_forward (j : FullMap N M) (im : Im_d j.map)
    {T : N.Domain} (tr : N.TransitiveSet T) (σ : Sentence)
    (ok : (relativeModel W T).SatisfiesSentence σ) :
    (relativeModel Z (j.map T)).SatisfiesSentence σ := by
  have i := la_inner_l W tr
  let h : FullMap (relativeModel W T) M :=
    (show FullMap (relativeModel W T) N from ⟨Subtype.val,i.inj,i.full⟩).composed j
  have all := la_model_all_l W tr
  have onto : Im_d h.map := by
    refine ⟨h.inj,h.full,?_⟩
    intro b ob
    obtain ⟨a,rfl⟩ := im.ord b ob
    have oa := (@KP.kp_ord_image_l _ _ (ZF.modelsKP W) K j.map j.inj j.full).mpr ob
    obtain ⟨x,eq⟩ := i.ord _ oa
    exact ⟨x,congrArg j.map eq⟩
  obtain ⟨_,_,_,agree⟩ := gh_kw_generated_copy Z (la_model_zf_l T W tr) h onto all
  exact (agree σ).mp ok

include W in
theorem gh_kw_core_includes (j : FullMap N M) (im : Im_d j.map) (σ : Sentence)
    {R Y T τ : N.Domain} (o : N.IsOrdinal τ) (ys : N.MemberSubset Y τ)
    (y : Seed (M:=N) Y R T) (all : ∀ a, La_d T a)
    (each : ∀ B S, N.MemberSubset B R → Seed (M:=N) B R S →
      (relativeModel W S).SatisfiesSentence σ)
    (d : M.Domain) :
    ∃ p Γ, KPair_d M p (j.map Y) d ∧ (hb_model_l Z p).Models ZFC ∧
      Hb_d p (j.map Y) ∧ GhKWSymmetricCore (M:=M) σ p (j.map R) Γ ∧
      ∀ B, N.MemberSubset B R → M.mem (j.map B) Γ := by
  obtain ⟨p,pair⟩ := J.total (j.map Y) d
  obtain ⟨Γ,core⟩ := gh_kw_core_exists Z σ p (j.map R)
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP W) K j.map j.inj j.full
  have hY : Hb_d p (j.map Y) := by
    apply ha_of_members_l Z (oa_bracket_l.mpr (ob_pair_components_l Z p (ob_parameter_l Z p) pair).1)
    intro v vy
    obtain ⟨b,by',rfl⟩ := (j.full Y v).mp vy
    exact ha_ordinal_l Z false p (ord.mp (o.mem (ys _ by')))
  refine ⟨p,Γ,pair,hb_model_zfc_l Z p,hY,core,fun B br => ?_⟩
  obtain ⟨S,s⟩ := seed_exists W B R
  obtain ⟨g,_,over,_⟩ := gh_kw_generated_copy Z W j im all
  have hit : La_d (j.map T) (j.map B) := over B ▸ (g.map B).property
  exact (gh_kw_core_exact Z core (s.image Z W im)).mpr
    ⟨(image_subset_iff_l j.map j.inj j.full).mpr br,
      ⟨j.map Y,j.map T,hY,y.image Z W im,hit⟩,
      gh_kw_rel_sentence_forward Z W j im s.transitive σ (each B S br s)⟩

#print axioms gh_kw_rel_sentence_forward
#print axioms gh_kw_core_includes
end UltimateL.Intro.RankMarker
