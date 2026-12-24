import UltimateL_WoodinGHNormIntrinsicMinimum
import UltimateL_WoodinGHReadyPairRank
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead

/-- Actual selected H predicate, not itself declared a real template. -/
def GhNormSelected {b : Basis M} (R x f g H : M.Domain) : Prop :=
  ∃ B P S β D t, GhNormCanonicalFrame Z (b:=b) R
    (GhNormActualRaw Z (ghNormExternalEval ghNormActualWindowRead) b.w R b.T x f g) H B P S β D t

/-- All canonical semantic candidates use the actual stage of their key
when evaluating a column. An arbitrary alternative witness to the raw
predicate cannot substitute an unrelated transitive Jensen level. -/
theorem gh_norm_selected_stage_read {b : Basis M} {R x f g H B P S β D t c r z : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (a : GhNormCanonicalFrame Z (b:=b) R
      (GhNormActualRaw Z (ghNormExternalEval ghNormActualWindowRead) b.w R b.T x f g) H B P S β D t)
    (rr : M.mem r R) (zr : M.mem z R) (p : GhCodePair b.w f g r z c) :
    GhNormCertValue R x f g (ghNormExternalEval ghNormActualWindowRead) H c ↔
      St_d D ghNormODRealRead_m (fun i => [z,r,t].get i) := by
  obtain ⟨_,P',S',D',T,L,G,raw,base,tags,_⟩ := a.legal_core
  have ep : P'=P := Z.1.eq_of_same_members _ _ fun v =>
    (raw.2.2.1 v).trans (a.genuine.downset v).symm
  subst P'
  have es := Seed.unique Z (show Seed (M:=M) P R S' from raw.2.2.2.1) a.genuine.seed
  subst S'
  have ed := ja_value_unique_l S (ZF.models_kpi_l Z) raw.2.2.2.2.1.2 a.genuine.level.2
  subst D'
  exact gh_norm_actual_packet_reads Z bs.reals idx a.genuine.mainSubset xr base tags rr zr p

/-- All actual selected packets answer every real exactly the same way;
the comparing input c is literally unchanged, including across different
raw charts, different real names and Wadge-equivalent generators. -/
theorem gh_norm_selected_all_real_agree {b : Basis M} {R x f g H H' : M.Domain}
    (bs : b.Valid Z R) (ad : AD_d J) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (ha : GhNormSelected Z (b:=b) R x f g H) (hb : GhNormSelected Z (b:=b) R x f g H') :
    ∀ c, M.mem c R → (GhNormCertValue R x f g (ghNormExternalEval ghNormActualWindowRead) H c ↔
      GhNormCertValue R x f g (ghNormExternalEval ghNormActualWindowRead) H' c) := by
  obtain ⟨B,P,S,β,D,t,a⟩ := ha
  obtain ⟨B',P',S',β',D',t',a'⟩ := hb
  intro c cr
  obtain ⟨r,rr,z,zr,cp⟩ := gh_ready_pair_onto Z bs.reals idx cr
  have same := gh_norm_canonical_actual_chi_agree Z bs ad a a' ghNormODRealRead_m r z
  exact (gh_norm_selected_stage_read Z bs idx xr a rr zr cp).trans
    (same.trans (gh_norm_selected_stage_read Z bs idx xr a' rr zr cp).symm)

/-- Genuine fourfold canonical selection with ambient globally minimal
passing row, without assuming any legal oracle, passing representative,
or winning chart. The only external generator B need not be successful,
minimal, or the original E. -/
theorem gh_norm_hard_selected_passing {b : Basis M} {R x f g E A S U β ζ θ B Y : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z b.w R b.T x f g E A S U β ζ) (mn : GhDegreeMinimum Z R b.T)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ H, GhNormSelected Z (b:=b) R x f g H ∧
      GhNormCertPassingRow Z b.w R b.T x f g (ghNormExternalEval ghNormActualWindowRead) H := by
  obtain ⟨H,γ,t,h⟩ := gh_norm_hard_actual_raw Z bs.reals idx bs.finite xr th zero hard br source gen
  obtain ⟨H',B',P,S',β',D,t',a,pass⟩ := gh_norm_actual_raw_minimum Z _ bs mn ⟨H,B,γ,t,h⟩
  exact ⟨H',⟨B',P,S',β',D,t',a⟩,pass⟩

#print axioms gh_norm_selected_all_real_agree
#print axioms gh_norm_hard_selected_passing
end UltimateL.Intro.RankMarker