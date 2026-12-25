import UltimateL_WoodinKWRelativeSentence
import UltimateL_Intro_Ultimate

/-! Set-sized lower core for the symmetric-model pointclass. The inner
witness a belongs to HOD[p] itself. Only elements of L(a,R) are used;
no assertion that the union of those relative hierarchies satisfies ZF
is necessary. The two tests are evaluated in the *set's own* L(B,R). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable (σ : Sentence) in
set_predicate GhKWChecked / ghKWChecked_m (B R) in M using Z.1,K,σ :=
  ⟪∃ p T, pair_sat_l(p,B,R) ∧ tc_sat_l(p,T) ∧
    pred_anchor_l[ghKWRel σ] (rowₛ[] , T, T)⟫

include Z in
theorem gh_kw_checked_iff (σ : Sentence) {B R T : M.Domain} (t : Seed (M:=M) B R T) :
    GhKWChecked (M:=M) σ B R ↔ (relativeModel Z T).SatisfiesSentence σ := by
  constructor
  · rintro ⟨p,U,pair,tc,valid⟩
    obtain rfl : U=T := (show Seed (M:=M) B R U from ⟨p,pair,tc⟩).unique Z t
    exact (gh_kw_rel_iff Z σ t.transitive).mp valid
  · intro valid
    obtain ⟨p,pair,tc⟩ := t
    exact ⟨p,T,pair,tc,(gh_kw_rel_iff Z σ tc.1).mpr valid⟩

variable (σ : Sentence) in
set_predicate GhKWCoreAt / ghKWCoreAt_m (p R B) in M using Z.1,K,σ :=
  ⟪(∃ a, ha_sat_l[false] (p,a) ∧ ∃ q S, pair_sat_l(q,a,R) ∧ tc_sat_l(q,S) ∧ la_sat_l(S,B)) ∧
    GhKWChecked(B,R)⟫

def GhKWSymmetricCore (σ : Sentence) (p R Γ : M.Domain) : Prop :=
  ∀ B, M.mem B Γ ↔ M.MemberSubset B R ∧ GhKWCoreAt (M:=M) σ p R B

include Z in
theorem gh_kw_core_exists (σ : Sentence) (p R : M.Domain) :
    ∃ Γ, GhKWSymmetricCore (M:=M) σ p R Γ := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtainₛ Γ,read := ⟪B ∈ P | GhKWCoreAt[σ] (p,R,B)⟫
  exact ⟨Γ,fun B => (read B).trans (and_congr (pow B) Iff.rfl)⟩

include Z in
theorem gh_kw_core_exact {σ : Sentence} {p R Γ B T : M.Domain}
    (core : GhKWSymmetricCore (M:=M) σ p R Γ) (t : Seed (M:=M) B R T) :
    M.mem B Γ ↔ M.MemberSubset B R ∧
      (∃ a S, Hb_d p a ∧ Seed (M:=M) a R S ∧ La_d S B) ∧
      (relativeModel Z T).SatisfiesSentence σ := by
  rw [core]
  unfold GhKWCoreAt
  rw [gh_kw_checked_iff Z σ t]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun ⟨a,h,q,S,pair,tc,inB⟩ => ⟨a,S,h,⟨q,pair,tc⟩,inB⟩,
    fun ⟨a,S,h,⟨q,pair,tc⟩,inB⟩ => ⟨a,h,q,S,pair,tc,inB⟩⟩

#print axioms gh_kw_checked_iff
#print axioms gh_kw_core_exists
#print axioms gh_kw_core_exact
end UltimateL.Intro.RankMarker
