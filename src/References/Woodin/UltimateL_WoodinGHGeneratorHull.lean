import UltimateL_WoodinGHAlternativeOriginalGraph
import UltimateL_WoodinGHShortCutFamily

/-! Obtain a real-sized replacement by taking the hull *inside* the
generator's model. The given ordinal formula is transferred whole, with
its existential ordinal variable: we never assume its matrix bounded. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_native_original_defined_on {T x : M.Domain} (tr : M.TransitiveSet T)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (root : GhNativeRootDecoder (M:=M) T x φ) :
    DefinedOn (M:=M) T x := by
  obtain ⟨hx,raw⟩ := root
  let nt : Nonempty {v // M.mem v T} := ⟨⟨x,hx⟩⟩
  let L := rt_model_l T nt
  let a : L.Domain := ⟨x,hx⟩
  obtain ⟨q,oq,law⟩ := (gh_raw_od_model_truth L a φ cl).mp raw
  let ρ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
  have ord : M.IsOrdinal q.val := (KP.ord0_sat_l K (image_env_l (fun u : L.Domain => u.val) ρ) .newest).mp
    ((rt_model_delta_l tr nt (KP.ord0_delta_l .newest) ρ).mp oq)
  refine ⟨hx,q.val,ord,q.property,φ,cl,fun y hy z => ?_⟩
  let v : L.Domain := ⟨y,hy⟩
  have sat := sc_relative_sat_l tr nt φ cl
    (⟨Fin.cases v (fun _ => q),fun _ => q⟩ : Env L 2)
    (((⟨fun i => [q.val,z].get i,fun _ => q.val⟩ : Env M 2).push y).push T)
    .newest (fun i => .bound i.succ.castSucc) rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  exact sat.trans ((law v).trans ⟨fun eq => congrArg Subtype.val
    ((rt_model_ext_l Z.1 tr nt).eq_of_same_members v a eq),
    fun eq => by rw [show v = a from Subtype.ext eq]; exact fun _ => Iff.rfl⟩)

set_option maxHeartbeats 1800000 in
theorem gh_hull_on_ready_generator {w R x A S T : M.Domain}
    (real : Baire_d J w R) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (xr : M.mem x R) (tr : M.TransitiveSet T) (st : M.mem S T)
    (ready : GhReadyAt (M:=M) S T st) {φ : Formula 1 2} (cl : φ.FreeClosed)
    (root : GhNativeRootDecoder (M:=M) T x φ) :
    ∃ V G, M.TransitiveSet V ∧ M.IsSetFunctionFromTo J G R V ∧ M.IsSetSurjectiveOnto J G R V ∧
      (∃ sv : M.mem S V, GhReadyAt (M:=M) S V sv) ∧ GhNativeRootDecoder (M:=M) V x φ := by
  obtain ⟨F,fn,onto⟩ := seed_surjected_by_reals Z real ar seed
  have xs : M.mem x S := by
    have ts := seed.transitive
    obtain ⟨p,hp,tc⟩ := seed
    exact ts R (ts p tc.2.1 R ((hp R).mpr (.inr rfl))) x xr
  obtain ⟨_,_,layer,_,_⟩ := gh_ready_limit Z tr st ready
  have tsl := la_layer_l S (ZF.models_kpi_l Z) layer
  have named (y : M.Domain) (yt : M.mem y T) := la_transitive_l S (ZF.models_kpi_l Z) seed.transitive tsl yt
  have df := gh_native_original_defined_on Z tr cl root
  obtain ⟨V,G,tv,sv,gf,go,_,transfer,xv,_xt,move⟩ := downward_definition_real_surj_at_real
    Z real seed.transitive fn onto tr st xs named df
  let η : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
  let ν : Env (rt_model_l V ⟨⟨S,sv⟩⟩) 1 := ⟨fun _ => ⟨S,sv⟩,fun _ => ⟨S,sv⟩⟩
  have r := (ghReady_sat_l (rt_model_ext_l Z.1 tr _) η .newest).mpr ready
  have m := (transfer (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr r
  have yes := (ghReady_sat_l (rt_model_ext_l Z.1 tv _) ν .newest).mp m
  obtain ⟨_,raw⟩ := root
  exact ⟨V,G,tv,gf,go,⟨sv,yes⟩,xv,(move (gh_raw_od_m φ) (gh_raw_od_closed φ cl)).mpr raw⟩

#print axioms gh_native_original_defined_on
#print axioms gh_hull_on_ready_generator
end UltimateL.Intro.RankMarker
