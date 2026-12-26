import LowHCConstructible
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteUniform
variable {M : Structure.{0}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

/-- Bounded ordinal-size replacement for the HC constructible witness.
The transitive envelope is supplied, so S and a are literally fixed by
the collapse; the case of a large ordinal seed is not treated as HC. -/
theorem vp_small_constructible_ready_iff {w κ S a C : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ) (tr : M.TransitiveSet S)
    (ct : M.TransitiveSet C) (sc : M.mem S C) (ac : M.mem a C)
    (size : M.CardinalLessOrEqual J C κ) :
    La_d S a ↔ ∃ B,M.TransitiveSet B∧M.CardinalLessOrEqual J B κ∧M.mem a B∧
      ∃ sb : M.mem S B,GhReadyAt (M:=M) S B sb := by
  constructor
  · intro ha
    obtain ⟨U,ut,au,su,ready⟩ := relative_ready_carrier Z tr ha
    obtain ⟨L,ll⟩ := KP.intersection_exists_d K C U
    have lt : M.TransitiveSet L := fun p pl q qp =>
      (ll q).mpr ⟨ct p ((ll p).mp pl).1 q qp,ut p ((ll p).mp pl).2 q qp⟩
    have sub : M.MemberSubset L U := fun p hp=>((ll p).mp hp).2
    have sl := (ll S).mpr ⟨sc,su⟩
    have al := (ll a).mpr ⟨ac,au⟩
    obtain ⟨i,hij⟩ := ZF.exists_inclusionInjection Z J (fun p hp=>((ll p).mp hp).1)
    obtain ⟨j,jj⟩ := size
    have lc := ZF.exists_compositionInjection Z J hij jj
    obtain ⟨c,R,model,mem⟩ := smdl_membership_l J Z (X:=U) ⟨S,su⟩
    let native : Smem_d J c U R := ⟨model,mem⟩
    obtain ⟨N,d,Q,submodel,inc,nc,el⟩ :=
      selem_hull_bound_l J ZC hw inf model sub lc
    obtain ⟨B,P,tB,iso,law⟩ := mc_collapse_l (ZF.models_kpi_l Z)
      ((selem_sigma1_sub_l J Z hw native submodel el).extensional_l Z.1 ut)
    obtain ⟨b,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z hw iso (smem_sub_l J native submodel)
    have jF := el'.target_sub_l J Z.1 submodel el
    have pB := iso.bijection_l K
    have fixed x (xl : M.mem x L) : M.PairMember J x x j := by
      obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (inc x xl)
      have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) lt inc xl ((law x y).mp xy).2
      subst y
      exact (inv x x).mpr xy
    have sb := jF.1.1.input_mem_of_pairMember (fixed S sl)
    have ab := jF.1.1.input_mem_of_pairMember (fixed a al)
    let η : Env (rt_model_l U ⟨⟨S,su⟩⟩) 1 := ⟨fun _=>⟨S,su⟩,fun _=>⟨S,su⟩⟩
    let ρ : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 1 := ⟨fun _=>⟨S,sb⟩,fun _=>⟨S,sb⟩⟩
    let ψ := ghReady_m (.newest : Term 1)
    have ψc := ghReady_m_freeClosed (.newest : Term 1) rfl
    have eq := (smem_formula_l J memB _ ψ ρ).trans
      ((smap_source_l J Z hw memB.1 native.1 jF ψ ψc
        ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (fun _=>fixed S sl)).trans (smem_formula_l J native _ ψ η).symm)
    have rb : GhReadyAt (M:=M) S B sb := (ghReady_sat_l (rt_model_ext_l Z.1 tB _) ρ .newest).mp
      (eq.mpr ((ghReady_sat_l (rt_model_ext_l Z.1 ut _) η .newest).mpr ready))
    obtain ⟨h,hb⟩ := nc
    obtain ⟨r,rf,_⟩ := ZF.exists_inverseBijection Z J pB
    have small := ZF.exists_compositionInjection Z J rf hb
    exact ⟨B,tB,small,ab,sb,rb⟩
  · rintro ⟨B,bt,_,ab,sb,rd⟩
    obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z bt sb rd
    exact ⟨β,B,lev,ab⟩

#print axioms vp_small_constructible_ready_iff
end UltimateL.RouteCol

