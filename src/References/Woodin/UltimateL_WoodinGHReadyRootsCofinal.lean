import UltimateL_WoodinGHReadyHullTraceBound
import UltimateL_WoodinGHClopenLayerNames
import UltimateL_WoodinRemark44DownwardJensen

/-! In the very same generated universe, true ready Jensen layers
passing the original decoder occur cofinally below Θ, for each fixed
OD real x. This is a cofinality statement about possible witnesses,
not an assertion that the least witness is large, nor a homogeneous
presentation of any of the constructed levels. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
/-- Keep *all elements* of a prescribed real-surjected transitive
initial segment fixed through a genuine elementary hull collapse. -/
theorem gh_hull_fix_initial_segment {w R S F U L G u : M.Domain}
    (real : Baire_d J w R) (trS : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo J F R S) (fO : M.IsSetSurjectiveOnto J F R S)
    (trU : M.TransitiveSet U) (lU : M.MemberSubset L U)
    (trL : M.TransitiveSet L) (ul : M.mem u L)
    (gF : M.IsSetFunctionFromTo J G R L) (gO : M.IsSetSurjectiveOnto J G R L)
    (uL : ∀ y, M.mem y U → La_d S y) :
    ∃ B H, M.TransitiveSet B ∧ M.MemberSubset L B ∧
      M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      ∀ (x : M.Domain), M.mem x L → ∀ (xB : M.mem x B) (xU : M.mem x U)
        (ψ : Formula 1 1), ψ.FreeClosed →
        (Formula.satisfies (⟨fun _ => ⟨x,xB⟩,fun _ => ⟨x,xB⟩⟩ : Env (rt_model_l B ⟨⟨x,xB⟩⟩) 1) ψ ↔
          Formula.satisfies (⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩ : Env (rt_model_l U ⟨⟨x,xU⟩⟩) 1) ψ) := by
  obtain ⟨c,T,model,mem⟩ := smdl_membership_l J Z (X := U) ⟨u,lU u ul⟩
  let native : Smem_d J c U T := ⟨model,mem⟩
  obtain ⟨C,codes⟩ := scode_exists_l J Z real.1
  obtain ⟨z,k,f,i,_sg,sz,_,_⟩ := source_compile_l J Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have cne : ∃ y, M.mem y C := ⟨z,(codes z).mpr ⟨k,f,i,sz⟩⟩
  obtain ⟨N,d,Q,inc,⟨h,hF,hO⟩,sub,el⟩ := real_elementary_hull_surj Z real trS fF fO
    model codes cne uL lU ul ⟨G,gF,gO⟩
  obtain ⟨B,P,tB,iso,lawP⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((selem_sigma1_sub_l J Z real.1 native sub el).extensional_l Z.1 trU)
  obtain ⟨e,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z real.1 iso (smem_sub_l J native sub)
  have jF := el'.target_sub_l J Z.1 sub el
  have pB := iso.bijection_l K
  have fixed x (xl : M.mem x L) : M.PairMember J x x j := by
    obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (inc x xl)
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) trL inc xl ((lawP x y).mp xy).2
    subst y
    exact (inv x x).mpr xy
  obtainₛ H,HF,read := ⟪P ∘ h⟫ via hF,pB.1.1
  refine ⟨B,H,tB,fun x xl => jF.1.1.input_mem_of_pairMember (fixed x xl),HF,?_,?_⟩
  · intro y hy
    obtain ⟨v,vN,vy⟩ := pB.2 y hy
    obtain ⟨r,rR,rv⟩ := hO v vN
    exact ⟨r,rR,(read r y).mpr ⟨rR,v,rv,vy⟩⟩
  · intro x xl xB xU ψ cl
    let ρ : Env (rt_model_l B ⟨⟨x,xB⟩⟩) 1 := ⟨fun _ => ⟨x,xB⟩,fun _ => ⟨x,xB⟩⟩
    let η : Env (rt_model_l U ⟨⟨x,xU⟩⟩) 1 := ⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩
    exact (smem_formula_l J memB _ ψ ρ).trans
      ((smap_source_l J Z real.1 memB.1 native.1 jF ψ cl ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩
        (fun _ => fixed x xl)).trans (smem_formula_l J native _ ψ η).symm)

set_option maxHeartbeats 1800000 in
/-- The same real and the same formula, with the full readiness tests;
the initial segment whose elements must survive can be prescribed. -/
theorem gh_ready_original_root_above_segment {w R θ A S L G x : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x)
    (trL : M.TransitiveSet L) (sl : M.mem S L)
    (gF : M.IsSetFunctionFromTo J G R L) (gO : M.IsSetSurjectiveOnto J G R L) :
    ∃ β B H, M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β B ∧
      M.TransitiveSet B ∧ M.MemberSubset L B ∧
      M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      (∃ st : M.mem S B, GhReadyAt (M := M) S B st) ∧
      GhNativeRootDecoder (M := M) B x decode := by
  obtain ⟨f,fn,onto⟩ := seed_surjected_by_reals Z real ar seed
  have trS := seed.transitive
  have xS : M.mem x S := by
    obtain ⟨p,hp,tc⟩ := seed
    exact trS R (trS p tc.2.1 R ((hp R).mpr (.inr rfl))) x xr
  have xl := trL S sl x xS
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let tag : Lr_formula := ⟨1,gh_raw_od_m decode,gh_raw_od_closed decode decode_closed⟩
  obtain ⟨α,U,v,_,lu,ref⟩ := ZF.lr_finite_l J Z [test,tag] L
  have trU := v_transitive_l J v
  have lU : M.MemberSubset L U := trU L lu
  obtain ⟨B,H,tB,lB,hF,hO,move⟩ :=
    gh_hull_fix_initial_segment Z real trS fn onto trU lU trL sl gF gO (fun y _ => all y)
  have sU := lU S sl
  have sB := lB S sl
  have xU := lU x xl
  have xB := lB x xl
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,sU⟩⟩) 1 := ⟨fun _ => ⟨S,sU⟩,fun _ => ⟨S,sU⟩⟩
  let ν : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1 := ⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩
  have ready : GhReady_d S :=
    ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  have rr : Lr_reflect_d (M := M) (ghReady_m .newest) U := ref test (.head _)
  have inside := (rr ρ (fun _ => sU)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready)
  have localU := (sc_relative_sat_l trU _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl
    (fun i => Fin.cases rfl (fun k => k.elim0) i)).mp inside
  have localB := (move S sl sB sU (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr localU
  have good : GhReadyAt (M := M) S B sB :=
    (ghReady_sat_l (rt_model_ext_l Z.1 tB _) ν .newest).mp localB
  obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z tB sB good
  have cover := partialRealCode_of_surjection Z (fun _ => id) hF hO
  have rrX : Lr_reflect_d (M := M) (gh_raw_od_m decode) U := ref tag (.tail _ (.head _))
  let ρx : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let ηx : Env (rt_model_l U ⟨⟨x,xU⟩⟩) 1 := ⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩
  have cl := gh_raw_od_closed decode decode_closed
  have sx := sc_relative_sat_l trU _ (gh_raw_od_m decode) cl ηx (ρx.push U)
    .newest (fun i => .bound i.succ) rfl (fun i => Fin.cases rfl (fun k => k.elim0) i)
  exact ⟨β,B,H,partial_level_below_theta Z th trS lev cover,lim,lev,tB,lB,hF,hO,⟨sB,good⟩,
    xB,(move x xl xB xU _ cl).mpr (sx.mp ((rrX ρx (fun _ => xU)).mp (gh_decode_at_od Z od)))⟩

set_option maxHeartbeats 1400000 in
/-- No fixed strict cutoff below Θ bounds *all* passing original roots.
This does not exclude a separate argument giving a small first one. -/
theorem gh_ready_original_roots_cofinal {w R θ A S x ℓ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x)
    (lt : M.mem ℓ θ) :
    ∃ β B H, M.mem ℓ β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β B ∧
      M.TransitiveSet B ∧ M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      (∃ st : M.mem S B, GhReadyAt (M := M) S B st) ∧
      GhNativeRootDecoder (M := M) B x decode := by
  let zf := ZF.models_kpi_l Z
  obtain ⟨γ,gt,lg⟩ := (gh_theta_limit Z real th).2.2 ℓ lt
  obtain ⟨L,dγ⟩ := ja_value_exists_l S zf γ
  have lv : Ja_d (M := M) S γ L := ⟨th.1.mem gt,dγ⟩
  have ll := ja_ordinal_subset_l zf seed.transitive lv.1 dγ ℓ lg
  obtain ⟨G,gF,gO⟩ := ja_below_theta_surjected_by_reals Z real th gt ar seed lv
  have tl := ja_transitive_l S zf seed.transitive lv.2
  have sl : M.mem S L := by
    obtain ⟨a,ag,min⟩ := KP.mem_minimal_exists_d K ⟨ℓ,lg⟩
    obtain ⟨D,d⟩ := ja_value_exists_l S zf a
    have eq := Relative.ja_zero_l S zf (fun v va => min v (lv.1.transitive a ag v va) va) d
    exact eq ▸ ja_mem_l S zf ag d lv.2
  obtain ⟨β,B,H,bt,lim,lev,tB,lB,hF,hO,⟨st,ready⟩,root⟩ :=
    gh_ready_original_root_above_segment Z real th ar seed all xr od tl sl gF gO
  have lb := ((gh_native_jensen_ready_height Z lev tB st ready).2 ℓ).mpr ⟨lB ℓ ll,th.1.mem lt⟩
  exact ⟨β,B,H,lb,bt,lim,lev,tB,hF,hO,⟨st,ready⟩,root⟩

#print axioms gh_hull_fix_initial_segment
#print axioms gh_ready_original_root_above_segment
#print axioms gh_ready_original_roots_cofinal
end UltimateL.Intro.RankMarker
