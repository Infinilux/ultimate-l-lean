import UltimateL_WoodinGHNormFragmentHull
import YesMetaZFC.SetTheory.Collapse.Transport

/-! Honest Mostowski collapse of the successor's internal real-named hull.
The collapse graph is in the ambient model, not postulated inside U. A
chosen bounded formula and its entire finite query list transfer to the
transitive image, even when the original hull is not transitive. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1700000

variable {R S V U A H G C F : M.Domain} {extra : List M.Domain} {Φ : Lr_family}
structure GhNormFragmentCopy (S H C F : M.Domain) : Prop where
  transit : M.TransitiveSet C
  copy : Mc_iso_d (M:=M) H C F
  seed : Rd_entry_d S S F
  fixes : ∀ x,M.mem x S → Rd_entry_d x x F
  subsets : ∀ x,M.mem x H → M.MemberSubset x S → Rd_entry_d x x F

include Z in
theorem GhNormRealFragment.collapse (fr : GhNormRealFragment Z R S U A H G extra Φ)
    (ts : M.TransitiveSet S) : ∃ C F, GhNormFragmentCopy (M:=M) S H C F := by
  obtain ⟨C,F,tc,copy,read⟩ := mc_collapse_l K₁ fr.extensional
  have fix x (xh : M.mem x H) (xs : M.MemberSubset x S) : Rd_entry_d x x F := by
    obtain ⟨y,_,xy⟩ := copy.function.2.1 x xh
    exact (mc_fixed_subset_l K₁ ts fr.seed xs ((read x y).mp xy).2).symm ▸ xy
  exact ⟨C,F,tc,copy,fix S fr.center (fun _=>id),fun x h=>fix x (fr.seed x h) (ts x h),fix⟩

theorem GhNormRealFragment.transfer (fr : GhNormRealFragment Z R S U A H G extra Φ)
    (ta : M.TransitiveSet A) (co : GhNormFragmentCopy (M:=M) S H C F)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (delta : φ.IsDelta0)
    (fragment : ∀ q∈ghPureQueries φ cl,q∈Φ)
    (a b : Fin n → M.Domain) (link : ∀ i,Rd_entry_d (a i) (b i) F) :
    Formula.satisfies ⟨a,fun _=>S⟩ φ ↔ Formula.satisfies ⟨b,fun _=>S⟩ φ := by
  have st := (co.copy.function.bound_l co.seed).2
  let hn : Nonempty {x // M.mem x H} := ⟨⟨S,fr.center⟩⟩
  let an : Nonempty {x // M.mem x A} := ⟨⟨S,fr.inclusion S fr.center⟩⟩
  let cn : Nonempty {x // M.mem x C} := ⟨⟨S,st⟩⟩
  let ρ : Env (rt_model_l H hn) n := ⟨fun i=>⟨a i,(co.copy.function.bound_l (link i)).1⟩,fun _=>⟨S,fr.center⟩⟩
  let η : Env (rt_model_l C cn) n := ⟨fun i=>⟨b i,(co.copy.function.bound_l (link i)).2⟩,fun _=>⟨S,st⟩⟩
  exact (rt_model_delta_l ta an delta (image_env_l (ghHullInc fr.inclusion hn an) ρ)).symm.trans
    ((fr.truth Z φ cl fragment ρ).symm.trans
      ((co.copy.toMc_map_d.formula_l hn cn φ cl ρ η link).trans (rt_model_delta_l co.transit cn delta η)))

#print axioms GhNormRealFragment.collapse
#print axioms GhNormRealFragment.transfer
end UltimateL.Intro.RankMarker
