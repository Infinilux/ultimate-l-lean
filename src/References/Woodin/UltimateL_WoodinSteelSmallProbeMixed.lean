import UltimateL_WoodinSteelMixedCoverage
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement

/-! A genuinely small forcing extension of the native model constructs
the alignment and verifies all thresholds for newly selected countable
subpools. The full catalog need not be countable. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC) {B R : M.Domain} {G : M.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R B G

theorem steel_small_probe_mixed_exact (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (e : FullMap M E) (values : ∀ x, Gval_d M B R B G x (e.map x))
    {w P κ θ U₀ C J Λ S D μ : M.Domain} (hw : M.IsOmega w) (inh : ∃ x, M.mem x P)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (μκ : M.mem μ κ)
    (names : M.IsCartesianProduct I S w B) (pow : M.IsPowerSetOf D S) (price : M.CardinalLessOrEqual I D μ)
    (pool : Rq_complete_pool_d w P κ U₀) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (budget : Rq_complement_budget_d Z w P U₀ κ θ Λ J) :
    let W := preserves_zf_l O Z gen
    let K := kp_pair_l (ZF.modelsKP W)
    ∀ (V L idx : E.Domain), E.MemberSubset V (e.map U₀) → E.CardinalLessOrEqual K V (e.map w) →
      Fseq_space_d K (e.map w) V L → E.IsSetInjectionFromTo K idx L (e.map w) →
      ∀ (Q T : M.Domain) (x : E.Domain), Fn0_d (e.map w) (e.map w) x →
        ((∃ f, Fn0_d (e.map w) (e.map Λ) f ∧ Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T)
          V idx (e.map θ) (e.map J) (e.map w) x f) ↔
          ¬ Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) V x) := by
  let W := preserves_zf_l O Z gen
  let CE := preserves_zfc_l O CM gen
  let k := ZF.modelsKP W
  let K := kp_pair_l k
  let XE := E
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,ck,_,_⟩ := check_map_l O Z gen hb
  have ec (a t) (ct : Check_d M b a t) : Qval_d M B R B G t (e.map a) :=
    ((gval_check_map_l O Z gen hb j ck a (e.map a)).mp (values a)) ▸ ck a t ct
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨_,forcing⟩ := sm_power_condition_bound_l Z names pow ⟨o,ow⟩
  obtain ⟨_,dp⟩ := price
  obtain ⟨u,ub⟩ := ZF.exists_compositionInjection Z I forcing dp
  have mono {i A B : M.Domain} (h : M.IsSetInjectionFromTo I i A B) :=
    image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair k) e.map e.inj e.full h
  obtain ⟨C',F,V',π,raised,bij,graph,_⟩ := rq_force_pool_l CM O gen hb e.inj e.full ec hw μκ ub pool old
  obtain ⟨C'',J',new,aligned⟩ := rq_reindex_charts_l Z W e.map e.inj e.full CE hw wN old raised bij graph
  obtain ⟨D',pD,ubD⟩ := sm_power_bound_l CM O gen hb e.inj e.full ec names pow
  obtain ⟨_,ut⟩ := ubD
  have size := ZF.exists_compositionInjection W K ut (mono dp)
  have card := small_cardinal_l O CM gen hw (budget.cardinal.1.transitive κ budget.above w wκ)
    (budget.cardinal.1.transitive κ budget.above μ μκ) ⟨u,ub⟩ hb e.map e.inj e.full ec budget.cardinal
  have oκ' := image_ordinal_l e.map e.inj e.full Z.1 (internal_foundation_l O Z gen) oκ
  obtain ⟨Y,H,β,pair,sH,βθ,sz⟩ := budget.words
  have pair' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair k) e.map e.inj e.full pair
  have sH' := image_fseq_l Z W e.map e.inj e.full hw wN sH
  intro _ _ V L idx sub small words ix Q T x fx
  obtainₛ Y₁,pY := ⟪V × (e.map P)⟫ using K
  obtain ⟨H₁,s₁⟩ := ZF.fseq_space_exists_l K W wN Y₁
  have alphabet : XE.MemberSubset Y₁ (e.map Y) := by
    intro p hp
    obtain ⟨a,av,d,dp',pair⟩ := (pY p).mp hp
    exact (pair' p).mpr ⟨a,sub a av,d,dp',pair⟩
  have seq : XE.MemberSubset H₁ (e.map H) := by
    intro t ht
    obtain ⟨n,nw,fn⟩ := (s₁ t).mp ht
    exact (sH' t).mpr ⟨n,nw,fn.mono_target_l K alphabet⟩
  obtainₛ inc,ii := ⟪H₁ ↪ (e.map H)⟫ using K via seq
  obtain ⟨_,si⟩ := sz
  have bound : ¬ XE.CardinalLessOrEqual K (e.map θ) H₁ := by
    rintro ⟨_,bad⟩
    obtain ⟨_,reduce⟩ := ZF.exists_compositionInjection W K bad ii
    exact ZF.cardinal_not_le_member_l K W card (e.mem.mpr βθ) (ZF.exists_compositionInjection W K reduce (mono si))
  exact steel_mixed_checks_exact Z W e CE hw inh old new aligned sub small pD size oκ'
    (e.mem.mpr μκ) (e.mem.mpr wκ) pY s₁ card.1 bound words ix (e.mem.mpr (budget.alphabet κ budget.above))
    budget.labels x fx

#print axioms steel_small_probe_mixed_exact
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
