import UBMaximalTraceCountable
import YesMetaZFC.Model.SetTheory.ProjectReflection
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

set_predicate VpSeedSyntax / vpSeedSyntax_m (A R T) in M using Z.1,K :=
  ⟪∃ p,pair_sat_l(p,A,R) ∧ tc_sat_l(p,T)⟫
set_predicate VpRankSyntax / vpRankSyntax_m (R S γ Y I δ k) in M using Z.1,K,J :=
  ⟪Formula.satisfies_isFunctionSpace_iff(Y,R,γ) ∧
    Formula.satisfies_isOrdinal_iff(δ) ∧
    (∀ f,f ∈ I ↔ f ∈ Y ∧ VpInvariant(S,f)) ∧
    Formula.satisfies_isFunctionFromTo_iff(k,I,δ) ∧
    Formula.satisfies_isSurjectiveOnto_iff(k,I,δ) ∧
    ∀ f g a b,rd_entry0_sat_l(f,a,k) → rd_entry0_sat_l(g,b,k) →
      (Formula.satisfies_extensionalEq_iff_eq(a,b) ↔ VpInvEq(R,S,f,g)) ∧
      (a ∈ b ↔ VpInvLt(R,S,f,g))⟫

set_predicate VpTraceHyp / vpTraceHyp_m (w R S U A c γ Y I δ k T) in M using Z,Z.1,K,J :=
  ⟪baire_sat_l(w,R) ∧ dc_sat_l(w) ∧
    (∀ a ∈ S,Formula.satisfies_isOrdinal_iff(a)) ∧
    Formula.satisfies_isOrdinal_iff(γ) ∧ w ⊆ γ ∧ S ⊆ γ ∧ c ∈ R ∧
    VpRankSyntax(R,S,γ,Y,I,δ,k) ∧ VpCodeImage(R,S,I,δ,k,U) ∧
    (∀ x T' d a,x ∈ R → RelLe(S,c,x) → VpSeedSyntax(S,x,T') → RelDegree(R,S,x,d) →
      (∀ y,y ∈ a ↔ y ∈ A ∧ y ∈ d) → la_sat_l(T',a)) ∧
    A ⊆ R ∧ (∀ x ∈ R,∀ y ∈ R,RelLe(S,x,y) ↔ RelLe(U,x,y)) ∧
    VpSeedSyntax(U,R,T)⟫


theorem vp_rank_syntax_iff {R S γ Y I δ k : M.Domain} :
    VpRankSyntax Z R S γ Y I δ k ↔ VpRankTable Z R S γ Y I δ k := by
  exact ⟨fun ⟨space,ord,inv,fn,onto,read⟩=>⟨space,ord,inv,fn,onto,read⟩,
    fun t=>⟨t.space,t.ordinal,t.inv,t.fn,t.onto,t.read⟩⟩

/-- Remove the host enumeration hypothesis by reflecting the exact
finite input formula to a countable elementary model of ZF+AD.
Nothing about the host model's wellfoundedness is assumed. -/
theorem vp_trace_representation
    {w R S U A c γ Y I δ k T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (cr : M.mem c R)
    (rank : VpRankTable Z R S γ Y I δ k)
    (code : VpCodeImage (M:=M) R S I δ k U)
    (capture : ∀ x T d a,M.mem x R → RelLe S c x → Seed (M:=M) S x T → RelDegree R S x d →
      (∀y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d T a)
    (asub : M.MemberSubset A R)
    (same : ∀ x y,M.mem x R → M.mem y R → (RelLe S x y ↔ RelLe U x y))
    (seed : Seed (M:=M) U R T) :
    La_d T A := by
  let ρ : Env M 12 := ⟨fun i=>[w,R,S,U,A,c,γ,Y,I,δ,k,T].get i,fun _=>w⟩
  let φ : Formula 1 12 := vpTraceHyp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
  let ψ : Formula 1 12 := la_m (.bound 11) (.bound 4)
  have φc : φ.FreeClosed := vpTraceHyp_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have ψc : ψ.FreeClosed := la_m_freeClosed _ _ rfl rfl
  have hZFAD : M.Models ZFAD := by
    refine ⟨Z.1,?_⟩
    intro s ax
    cases ax with
    | zf h => exact Z.2 s h
    | ad => exact (ad_axiom_sat_l K).mpr ad
  have φsat : Formula.satisfies ρ φ := (vpTraceHyp_sat_l Z ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)).mpr
    ⟨real,dc,ordS,oγ,wg,sg,cr,(vp_rank_syntax_iff Z).mpr rank,code,capture,asub,fun x xr y yr=>same x y xr yr,seed⟩
  obtain ⟨N,ext,models,η,reflect,enum,onto⟩ := YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.countable_env_l M Z.1 ρ
  have W : N.Models ZF := (models ZF).mpr Z
  have WAD : N.Models ZFAD := (models ZFAD).mpr hZFAD
  have newad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (WAD.2 _ ZFAD.Axiom.ad)
  have hs := (vpTraceHyp_sat_l W η
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)).mp
    ((reflect φ φc).mp φsat)
  obtain ⟨real',dc',ordS',oγ',wg',sg',cr',rank',code',capture',asub',same',seed'⟩ := hs
  have ans := vp_trace_representation_countable W enum onto real' newad dc' ordS' oγ' wg' sg' cr'
    ((vp_rank_syntax_iff W).mp rank') code' capture' asub' (fun x y xr yr=>same' x xr y yr) seed'
  have ψsat : Formula.satisfies η ψ := (la_sat_l (ZF.modelsKP W) η (.bound 11) (.bound 4)).mpr ans
  exact (la_sat_l K ρ (.bound 11) (.bound 4)).mp ((reflect ψ ψc).mpr ψsat)

#print axioms vp_trace_representation
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
