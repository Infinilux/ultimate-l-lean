import UBDerivedFixedStageShrink
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (CZ:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CZ
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

include CZ in
theorem vp_shrink_ground_pair (count:∃ d:Nat→M.Domain,Function.Surjective d)
    {w R B Ω Y F T S μ Q L b D U:M.Domain}
    (old:GroundPair Z w R B Ω Y F T S) (inf:M.IsInfiniteCardinal J w μ)
    (qsz:M.CardinalLessOrEqual J Q μ) (O:Cond_order_d M Q L Q)
    (bp:M.mem b Q) (top:∀ p,M.mem p Q→Rd_entry_d p b L)
    (dp:M.IsCartesianProduct J D w w) (pool:Ck_pool_d Q b D U) (small:M.CardinalLessOrEqual J U μ)
    (comp:QComplements Q L w Y F T S) :
    ∃ Y' F' T' S',GroundPair Z w R B μ Y' F' T' S' ∧ QComplements Q L w Y' F' T' S' := by
  obtain ⟨A,j,Y₀,F₀,T₀,S₀,Y',F',T',S',c,sub,ji,p₀,w₀,t₀,s₀,tn,sn,p₁,w₁,ci,t₁,s₁,tr,sr,comp'⟩:=
    vp_fixed_stage_tree_shrink CZ count old inf qsz O bp top dp pool small comp
  obtain ⟨real,prod,words,tp,ts,sign⟩:=old
  let identity:=FullMap.identity M
  have pos x: Tp_projection_d J w w Y' F' T' x→Tp_projection_d J w w Y F T x:=by
    intro h
    obtain ⟨b,bf,br,lx,_⟩:=(vp_subalphabet_projection Z sub prod p₀ words w₀ tn).mp
      ((recode_projection_image Z Z identity real.1 ci w₀ w₁ t₀ tr x).mp h)
    exact ⟨b,bf,br,lx⟩
  have neg x: Tp_projection_d J w w Y' F' S' x→Tp_projection_d J w w Y F S x:=by
    intro h
    obtain ⟨b,bf,br,lx,_⟩:=(vp_subalphabet_projection Z sub prod p₀ words w₀ sn).mp
      ((recode_projection_image Z Z identity real.1 ci w₀ w₁ s₀ sr x).mp h)
    exact ⟨b,bf,br,lx⟩
  obtain ⟨d,onto⟩:=count
  obtain ⟨G,gen,bg⟩:=internal_generic_l O d onto bp (fun eq=>KP.mem_irrefl_d K Q (eq ▸ bp))
  let E:=extension_l M Z Q L Q G
  let ZE:=preserves_zf_l O Z gen
  let KE:=ZF.modelsKP ZE
  let I:=kp_pair_l KE
  obtain ⟨em,ck,full,inj⟩:=check_map_l O Z gen bg
  have wE:=image_omega_kp_l em inj full Z KE real.1
  have ground a:=(gval_check_map_l O Z gen bg em ck a (em a)).mpr rfl
  have total:=Cr_force_cover_d.truth_l CZ (force_cover_of_complement Z O ((qComplements_iff Q L w Y' F' T' S').mp comp')) O gen em ground
  have all x (xr:Fn0_d w w x):Tp_projection_d J w w Y' F' T' x∨Tp_projection_d J w w Y' F' S' x:=by
    have xf:=fn0_function_l K xr
    have xE:=image_fn0_weak_l K ZE.1 em inj full xr
    rcases total (em x) xE with tp'|ts'
    · exact .inl (tp_projection_reflect_l Z ZE em inj full real.1 wE (ZFC.dc_l J CZ real.1) p₁ w₁ t₁ xf tp')
    · exact .inr (tp_projection_reflect_l Z ZE em inj full real.1 wE (ZFC.dc_l J CZ real.1) p₁ w₁ s₁ xf ts')
  refine ⟨Y',F',T',S',⟨real,p₁,w₁,t₁,s₁,?_⟩,comp'⟩
  intro x xr
  refine ⟨⟨fun h=>(sign x xr).1.mp (pos x h),fun h=>?_⟩,
    ⟨fun h=>(sign x xr).2.mp (neg x h),fun h=>?_⟩⟩
  · rcases all x xr with p|n
    · exact p
    · exact ((sign x xr).2.mp (neg x n) h).elim
  · rcases all x xr with p|n
    · exact (h ((sign x xr).1.mp (pos x p))).elim
    · exact n

#print axioms vp_shrink_ground_pair
end UltimateL.HODSeat.RelativeDegree.Vopenka
