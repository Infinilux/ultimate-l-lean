import ColumnReadyCutRank
import UltimateL_WoodinGHLocalHullSetup
import UltimateL_WoodinGHLocalSeedChart
import UltimateL_WoodinGHLocalNamePresentation
import UltimateL_WoodinGHLocalSkolemPick
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

theorem vp_wadge_cut_pick {w R f g A S U β G ζ h : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U)
    (zβ : M.mem ζ β) (hU : M.mem h U)
    (hf : M.IsSetFunctionFromTo I h G ζ) (ho : M.IsSetSurjectiveOnto I h G ζ) :
    ∃ C B H,M.mem C U∧M.mem B U∧M.mem H U∧M.IsCartesianProduct I B C R∧
      M.IsSetFunctionFromTo I H B C∧
      ∀i,M.mem i ζ→∃r,M.mem r R∧∃p,M.mem p B∧KPair_d M p i r∧
        ∃X,M.mem X G∧Rd_entry_d p X H∧Rd_entry_d X i h := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have zU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 ζ zβ
  obtain ⟨i,iβ,T,jT,keep⟩ := gh_support_finite Z lim lev [G,ζ,R] (by simp [gU,zU,rU])
  obtain ⟨a,suc⟩ := KP.exists_successor K i
  have aβ := gh_native_jensen_index_below Z lim iβ suc
  obtain ⟨C,jC⟩ := ja_value_exists_l S K₁ a
  let jCa : Ja_d S a C := ⟨lim.1.mem aβ,jC⟩
  have cU := ja_mem_l S K₁ aβ jC lev.2
  have aU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 a aβ
  have step := jh_step_spec_l K₁ (ja_successor_l S K₁ jT.1 suc jT.2 jC)
  have trC := ja_transitive_l S K₁ seed.transitive jC
  have gC := step.2.1 G (keep G (by simp))
  have zC := step.2.1 ζ (keep ζ (by simp))
  have rc := step.2.1 R (keep R (by simp))
  obtain ⟨FS,fsU,fs,fo⟩ := gh_local_seed_surj Z real idx lim lev su ar seed
  obtain ⟨P,L,Chart,pU,_,lU,well,_,chU,cover,single,typed⟩ :=
    gh_local_named_jensen Z real idx lim seed.transitive lev su ready rU cU aU
      ⟨i,suc.predecessor_mem⟩ jCa fsU fs fo
  obtain ⟨PR,prU,pr⟩ := gh_club_product Z rud pU rU
  obtain ⟨B,bU,bc⟩ := gh_club_product Z rud cU rU
  have val p r y : GhBoundedNameVal (M:=M) PR Chart p r y ↔ GhLocalNameVal Chart p r y := by
    constructor
    · rintro ⟨q,_,pa,ay⟩
      exact ⟨q,pa,ay⟩
    · rintro ⟨q,pa,ay⟩
      obtain ⟨pp,rr,_⟩ := typed p r y ⟨q,pa,ay⟩
      exact ⟨q,(pr q).mpr ⟨p,pp,r,rr,pa⟩,pa,ay⟩
  obtain ⟨H,hu,Hf,pick⟩ := gh_local_skolem_apply Z lim seed.transitive lev rU cU pU prU chU lU hU rc well
    (fun p r y y' h h'=>single p r y y' ((val p r y).mp h) ((val p r y').mp h'))
    (fun y yc=>by obtain ⟨p,pp,r,rr,hit⟩ := cover y yc; exact ⟨p,r,pp,rr,(val p r y).mpr hit⟩)
    bU bc
  refine ⟨C,B,H,cU,bU,hu,bc,Hf,?_⟩
  intro i iz
  obtain ⟨Y,yG,yi⟩ := ho i iz
  have ic := trC ζ zC i iz
  obtain ⟨r,p,X,rr,pi,xc,px,xi⟩ := pick i Y ic (trC G gC Y yG) yi
  exact ⟨r,rr,p,(bc p).mpr ⟨i,ic,r,rr,pi⟩,pi,X,hf.input_mem_of_pairMember xi,px,xi⟩

#print axioms vp_wadge_cut_pick
end UltimateL.RouteCol
