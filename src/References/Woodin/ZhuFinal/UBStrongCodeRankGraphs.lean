import UBStrongCodeRankBound
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

include Z in
theorem vp_config_space {w X : M.Domain} :
    ∃ P,∀ p,M.mem p P ↔ M.IsSetFunctionFromTo J p w X := by
  obtain ⟨B,prod⟩ := KP.kprod_exists_l K w X
  obtainₛ P,law := ⟪p ∈ 𝒫(B) | Fn0_d(w,X,p)⟫
  refine ⟨P,fun p=>(law p).trans ⟨fun h=>fn0_function_l K h.2,fun h=>?_⟩⟩
  have fn := fn0_of_function_l K h
  exact ⟨fun t tp=>(prod t).mpr (fn.1 t tp),fn⟩

/- Actual ternary rank graph over D × (P × γ). -/
include Z in
theorem vp_rank_graph_exists {D P γ U G F Q w π H σ : M.Domain} :
    ∃ R,∀ d p b,VpHere R d p b ↔ M.mem d D ∧ M.mem p P ∧ M.mem b γ ∧
      VpConfigRank U G F Q w π H σ d p b := by
  obtain ⟨V,vp⟩ := KP.kprod_exists_l K P γ
  obtain ⟨W,wp⟩ := KP.kprod_exists_l K D V
  obtainₛ R,rl := ⟪t ∈ W | ∃ d p b u,kpair0_sat_l(t,d,u) ∧ kpair0_sat_l(u,p,b) ∧
    VpConfigRank(U,G,F,Q,w,π,H,σ,d,p,b)⟫
  refine ⟨R,fun d p b=>?_⟩
  constructor
  · rintro ⟨u,upb,t,tdu,tr⟩
    obtain ⟨tw,d',p',b',u',tdu',upb',r⟩ := (rl t).mp tr
    obtain ⟨rfl,rfl⟩ := J.injective tdu' tdu
    obtain ⟨rfl,rfl⟩ := J.injective upb' upb
    obtain ⟨d',dd,u',uv,tdu'⟩ := (wp t).mp tw
    obtain ⟨rfl,rfl⟩ := J.injective tdu' tdu
    obtain ⟨p',pp,b',bg,upb'⟩ := (vp _).mp uv
    obtain ⟨rfl,rfl⟩ := J.injective upb' upb
    exact ⟨dd,pp,bg,r⟩
  · rintro ⟨dd,pp,bg,r⟩
    obtain ⟨u,upb⟩ := J.total p b
    obtain ⟨t,tdu⟩ := J.total d u
    exact ⟨u,upb,t,tdu,(rl t).mpr ⟨(wp t).mpr ⟨d,dd,u,(vp u).mpr ⟨p,pp,b,bg,upb⟩,tdu⟩,
      d,p,b,u,tdu,upb,r⟩⟩

/- Actual ternary blocking label graph over D × (P × V). -/
include Z in
theorem vp_block_graph_exists {D P V U G F Q w π H σ : M.Domain} :
    ∃ B,∀ d p i,VpHere B d p i ↔ M.mem d D ∧ M.mem p P ∧ M.mem i V ∧
      VpConfigBlock U G F Q w π H σ d p i := by
  obtain ⟨V',vp⟩ := KP.kprod_exists_l K P V
  obtain ⟨W,wp⟩ := KP.kprod_exists_l K D V'
  obtainₛ R,rl := ⟪t ∈ W | ∃ d p b u,kpair0_sat_l(t,d,u) ∧ kpair0_sat_l(u,p,b) ∧
    VpConfigBlock(U,G,F,Q,w,π,H,σ,d,p,b)⟫
  refine ⟨R,fun d p b=>?_⟩
  constructor
  · rintro ⟨u,upb,t,tdu,tr⟩
    obtain ⟨tw,d',p',b',u',tdu',upb',r⟩ := (rl t).mp tr
    obtain ⟨rfl,rfl⟩ := J.injective tdu' tdu
    obtain ⟨rfl,rfl⟩ := J.injective upb' upb
    obtain ⟨d',dd,u',uv,tdu'⟩ := (wp t).mp tw
    obtain ⟨rfl,rfl⟩ := J.injective tdu' tdu
    obtain ⟨p',pp,b',bg,upb'⟩ := (vp _).mp uv
    obtain ⟨rfl,rfl⟩ := J.injective upb' upb
    exact ⟨dd,pp,bg,r⟩
  · rintro ⟨dd,pp,bg,r⟩
    obtain ⟨u,upb⟩ := J.total p b
    obtain ⟨t,tdu⟩ := J.total d u
    exact ⟨u,upb,t,tdu,(rl t).mpr ⟨(wp t).mpr ⟨d,dd,u,(vp u).mpr ⟨p,pp,b,bg,upb⟩,tdu⟩,
      d,p,b,u,tdu,upb,r⟩⟩

#print axioms vp_config_space
#print axioms vp_rank_graph_exists
#print axioms vp_block_graph_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
