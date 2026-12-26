import ColumnFixedMarkerHODFamily
import UltimateL_WoodinGHBoundedNativeImage
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
/-- Keep the complete actual HC family of old markers fixed while
taking a genuinely elementary, internally countable transitive copy
of a source set model. The original raw decoder is unchanged.
No claim is made about readiness or containing the larger real space. -/
theorem fixed_hc_marker_root_hull {w H T x : M.Domain}
    (hw : M.IsOmega w) (hc : HCActual (M:=M) w H)
    (tr : M.TransitiveSet T) (sub : M.MemberSubset H T) (xh : M.mem x H)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃B,M.TransitiveSet B∧HCActual (M:=M) w B∧M.MemberSubset H B∧
      GhNativeRootDecoder (M:=M) B x decode := by
  obtain ⟨U,h,ut,hu,hf,hi⟩ := hc
  have ui : M.IsSetInjectionFromTo I h U w := ⟨fn0_function_l K hf,fun a b c ac bc=>
    hi a ((fn0_function_l K hf).input_mem_of_pairMember ac) b
      ((fn0_function_l K hf).input_mem_of_pairMember bc) c
      ((fn0_function_l K hf).output_mem_of_pairMember ac) ac bc⟩
  obtain ⟨A,ar⟩ := KP.intersection_exists_d K U T
  have ac : M.CardinalLessOrEqual I A w := by
    obtain ⟨e,ef⟩ := ZF.exists_inclusionInjection Z I (fun a aa=>((ar a).mp aa).1)
    exact ZF.exists_compositionInjection Z I ef ui
  have at' : M.TransitiveSet A := fun a aa b ba=>(ar b).mpr
    ⟨ut a ((ar a).mp aa).1 b ba,tr a ((ar a).mp aa).2 b ba⟩
  have ha : M.MemberSubset H A := fun z zh=>(ar z).mpr ⟨ut H hu z zh,sub z zh⟩
  obtain ⟨c,R,sm,rr⟩ := smdl_membership_l I Z ⟨x,sub x xh⟩
  obtain ⟨X,d,S,B,F,j,e,V,hs,ax,xc,elem,bt,mc,bc,inv,bsm,map⟩ :=
    selem_hull_collapse_l C hw tr ⟨sm,rr⟩ (fun a aa=>((ar a).mp aa).2) ac
  have fixed z (zh : M.mem z H) : Rd_entry_d z z F := by
    have zx := ax z (ha z zh)
    obtain ⟨t,tb,zt⟩ := mc.function.2.1 z zx
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) at' ax (ha z zh) (mc.toMc_map_d.canonical_l (ZF.models_kpi_l Z) bt zt)
    exact eq.symm ▸ zt
  have hb : M.MemberSubset H B := fun z zh=>(fn0_function_l K mc.function).output_mem_of_pairMember (fixed z zh)
  have xb := hb x xh
  have xx := (inv x x).mpr (fixed x xh)
  let neB : Nonempty {z // M.mem z B} := ⟨⟨x,xb⟩⟩
  let neT : Nonempty {z // M.mem z T} := ⟨⟨x,sub x xh⟩⟩
  let ρ : Env (rt_model_l B neB) 1 := ⟨fun _=>⟨x,xb⟩,fun _=>⟨x,xb⟩⟩
  let η : Env (rt_model_l T neT) 1 := ⟨fun _=>⟨x,sub x xh⟩,fun _=>⟨x,sub x xh⟩⟩
  let ρ' : Env (smdl_structure_l I (R:=V) bsm.1.2.1) 1 := ⟨ρ.bound,ρ.free⟩
  let η' : Env (smdl_structure_l I (R:=R) sm.2.1) 1 := ⟨η.bound,η.free⟩
  have eq := (smem_formula_l I bsm neB (gh_raw_od_m decode) ρ).trans
    ((smap_source_l I Z hw bsm.1 sm map (gh_raw_od_m decode) (gh_raw_od_closed decode decode_closed) ρ' η'
      (fun _=>xx)).trans ((smem_formula_l I ⟨sm,rr⟩ neT (gh_raw_od_m decode) η).symm))
  obtain ⟨hx,truth⟩ := root
  have rootB : GhNativeRootDecoder (M:=M) B x decode := ⟨xb,eq.mpr truth⟩
  obtain ⟨Y,yr⟩ := KP.exists_insert K B B
  have yt : M.TransitiveSet Y := by
    intro a ay z za
    exact (yr z).mpr (.inl (((yr a).mp ay).elim (fun ab=>bt a ab z za) (fun e=>e ▸ za)))
  obtain ⟨i,ii⟩ := ZF.countable_insert_l I Z hw bc yr
  exact ⟨B,bt,⟨Y,i,yt,(yr B).mpr (.inr rfl),fn0_of_function_l K ii.1,fun a _ b _ k _ ak bk=>ii.2 a b k ak bk⟩,hb,rootB⟩

#print axioms fixed_hc_marker_root_hull
end UltimateL.RouteCol
