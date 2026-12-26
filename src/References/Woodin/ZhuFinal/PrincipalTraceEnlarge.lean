import PrincipalRankComparison
import UltimateL_WoodinGHIndexedTheta
import UltimateL_Intro_TaggedAD
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- The principal seed may be enlarged while retaining A and exceeding
ANY prescribed ordinal below the actual common Theta. This does NOT
assert capture of an elementary K after the change of seed. -/
theorem actual_cofinal_principal_extension {w R Γ A T : M.Domain}
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (big : Seed (M:=M) Γ R T) (ag : M.mem A Γ) :
    let D := relativeModel Z T
    let W := la_model_zf_l T Z big.transitive
    ∀ (v η γ : D.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v (big.real Z) →
      Theta (kp_pair_l (ZF.modelsKP W)) (big.real Z) η → D.mem γ η →
      ∃ B S, M.mem B Γ ∧ ∃ s : Seed (M:=M) B R S, La_d S A ∧
        ∀ θ : (relativeModel Z S).Domain,
        Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z s.transitive))) (s.real Z) θ →
        M.mem γ.val θ.val := by
  intro D W v η γ upper th gη
  let u := la_inner_l Z big.transitive
  let e : FullMap D M := ⟨Subtype.val,u.inj,u.full⟩
  let r := big.real Z
  obtain rfl : w=e.map v := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) upper.1)
  obtain ⟨μ,F,om,wm,gm,fn,onto⟩ := gh_seed_norm W upper th gη
  obtain ⟨b,br,test⟩ := shared_rank_compare_code Z W e (τ:=μ) (F:=F) upper real
  have sub : M.MemberSubset b.val R := by
    intro y yb
    obtain ⟨x,xb,rfl⟩ := (e.full b y).mp yb
    exact br x xb
  obtain ⟨p,T',pt,tc,law⟩ := tr
  let other : Seed (M:=M) Γ R T' := ⟨p,fun z=>(pt z).trans or_comm,tc⟩
  obtain rfl := big.unique Z other
  have bg := (law b.val).mpr ⟨sub,b.property⟩
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨d,sd,dw⟩ := real.1.1.2 z zw
  have ne : z≠d := fun eq=>zero z (eq.symm ▸ sd.predecessor_mem)
  obtain ⟨B,tag⟩ := tagged_exists Z (e.map v) z d R A b.val
  have bΓ := tag.mem Z real top zw dw ag bg
  obtain ⟨S,s⟩ := seed_exists Z B R
  obtain ⟨sa,sb⟩ := tag.parameters Z real s zero zw dw ne ((top A).mp ag).1 sub
  have oμ := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) (ZF.modelsKP Z)).mp om
  have nμ : ∃ x,M.mem x μ.val := by
    obtain ⟨i,_,iw⟩ := upper.1.1.1
    exact wm.elim (fun eq=>⟨i.val,eq ▸ iw⟩) (fun h=>⟨v.val,h⟩)
  have fV := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z))
    e.map e.inj e.full fn
  have foV := move_onto W Z e.inj e.full onto
  have norm := surjection_in_any_seed_naming_comparison Z (B:=B) (F:=e.map F) real s oμ fV foV sb sub test
  refine ⟨B,S,bΓ,s,sa,?_⟩
  intro θ th'
  have mt := (gh_seed_norm_at_iff_internal_theta Z s oμ nμ th').mp norm
  have ot := (image_ordinal_kp_iff_l Subtype.val (la_inner_l Z s.transitive).inj (la_inner_l Z s.transitive).full
    (ZF.modelsKP (la_model_zf_l S Z s.transitive)) (ZF.modelsKP Z)).mp th'.1
  exact gm.elim (fun eq=>eq.symm ▸ mt) (fun h=>ot.transitive μ.val mt γ.val h)

#print axioms actual_cofinal_principal_extension
end UltimateL.RouteOrdGame
