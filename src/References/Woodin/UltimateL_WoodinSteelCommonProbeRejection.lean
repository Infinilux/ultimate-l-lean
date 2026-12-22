import UltimateL_WoodinSteelCapturedRejection
import UltimateL_WoodinCommonSmallCover

/-! When a rank target and the surrounding universe use the same small
forcing, ground coverage of subsets of one small cardinal captures all
subsequent reals. No post-generic capture or new measure is assumed. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (CM : M.Models ZFC) (W : N.Models ZF) (b : FullMap M N)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {B R : M.Domain} (O : Cond_order_d M B R B)
variable {H : N.Domain → Prop} (gen : Generic_d N (b.map B) (b.map R) (b.map B) H)
local_alias "E" => extension_l N W (b.map B) (b.map R) (b.map B) H

theorem steel_common_probe_all_rejections
    (k : FullMap N E) (gk : ∀ a, Gval_d N (b.map B) (b.map R) (b.map B) H a (k.map a))
    {w P Q T A κ θ U C J Λ μ β z : M.Domain} {X : N.Domain}
    (carrier : ∀ y, N.mem y X ↔ ∃ a, b.map a = y)
    (closed : SubsetCover b μ) (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ) (inh : ∃ x, M.mem x P)
    (pool : Rq_complete_pool_d w P κ U) (old : Rq_pool_quotients_d Z w P θ U C J)
    (pair : M.IsCartesianProduct I Q w P) (words : Fseq_space_d I w Q A) (tree : Tree_d A T)
    (card : M.IsCardinal I θ) (wκ : M.mem w κ) (μκ : M.mem μ κ) (κθ : M.mem κ θ)
    (small : M.CardinalLessOrEqual I B μ) (βθ : M.mem β θ) (ordinarySize : M.CardinalLessOrEqual I A β)
    (zΛ : M.mem z Λ) (range : ∀ u a, Rq_label_bound_d J u a → M.mem a Λ) :
    let ZE := preserves_zf_l (image_cond_order_l (ZF.modelsKP Z) W.1 b.map b.inj b.full O) W gen
    let K := kp_pair_l (ZF.modelsKP ZE)
    let c := b.composed k
    ∀ V L idx, E.MemberSubset V (c.map U) → Fseq_space_d K (c.map w) V L → E.IsSetInjectionFromTo K idx L (c.map w) →
      ∀ x, Fn0_d (c.map w) (c.map w) x → ¬ Tp_projection_d K (c.map w) (c.map w) (c.map Q) (c.map A) (c.map T) x →
        ∃ f, Fn0_d (c.map w) (c.map Λ) f ∧ Rq_checks_d (c.map w) (c.map P) (c.map Q) (c.map T)
          V idx (c.map θ) (c.map J) (c.map w) x f := by
  let O' := image_cond_order_l (ZF.modelsKP Z) W.1 b.map b.inj b.full O
  let ZE := preserves_zf_l O' W gen
  let g := gen.ground_pull_l (ZF.modelsKP Z) W.1 b.map b.inj b.full
  let K := kp_pair_l (ZF.modelsKP ZE)
  let ZL := preserves_zf_l O Z g
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨j₀,jc,jf,ji⟩ := check_map_l O Z g hp
  have gj a := (gval_check_map_l O Z g hp j₀ jc a (j₀ a)).mpr rfl
  let j : FullMap M (extension_l M Z B R B (H ∘ b.map)) := ⟨j₀,ji,jf⟩
  obtain ⟨i,comm,read⟩ := common_lift_of_set_range Z W b O gen carrier j.map gj k.map gk
  obtainₛ D,prod := ⟪w × w⟫ using I
  have smD := ZF.infinite_product_l I Z hw inf inf.2 inf.2 prod
  have cover := common_small_subsetCover Z W b O gen closed hw inf small smD j.map gj k.map gk i comm
  have pN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) b.map b.inj b.full prod
  have pE := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full pN
  intro _ _ _ V L idx sub ws ix x fx no
  have inside : E.MemberSubset x (i.map (j.map D)) := by
    rw [comm]; exact fun v hv => (pE v).mpr (fx.1 v hv)
  obtain ⟨y,rfl⟩ := cover x inside
  have fy : Fn0_d (j.map w) (j.map w) y := (image_fn0_weak_iff_l (ZF.modelsKP ZL) ZE.1 i.map i.inj i.full).mpr
    (by simpa only [comm] using! fx)
  have inc : E.MemberSubset V (i.map (j.map U)) := by simpa only [comm] using! sub
  have wsv : Fseq_space_d K (i.map (j.map w)) V L := by simpa only [comm] using! ws
  have ixv : E.IsSetInjectionFromTo K idx L (i.map (j.map w)) := by simpa only [comm] using! ix
  have fail : ¬ Tp_projection_d K (i.map (j.map w)) (i.map (j.map w)) (i.map (j.map Q))
      (i.map (j.map A)) (i.map (j.map T)) (i.map y) := by simpa only [comm] using! no
  have ans := steel_captured_rejection_outer_labels CM O g j gj hw inh pool old pair words tree card wκ μκ κθ small
    βθ ordinarySize zΛ range ZE i inc wsv ixv y fy fail
  simpa only [comm] using! ans

#print axioms steel_common_probe_all_rejections
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
