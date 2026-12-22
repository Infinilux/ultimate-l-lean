import UltimateL_PrelimGraphUpsilon
import UltimateL_NamedCover

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
universe u v

variable {D : Structure.{u}} {a : Parameters D} (C : D.Models ZFC)
    {P R Q S T : D.Domain} {K H : D.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "W" => extension_l D (ZFC.models_zf_l C) P R P K
local notation "F" => extension_l D (ZFC.models_zf_l C) Q S Q H
variable {e : D.Domain → (extension_l D (ZFC.models_zf_l C) P R P K).Domain}
    {U Y B π σ d : (extension_l D (ZFC.models_zf_l C) P R P K).Domain}
    (h : CollapsedSide (N := extension_l D (ZFC.models_zf_l C) P R P K) a K e U Y B π σ d)
    (nb : Nonempty {x // (extension_l D (ZFC.models_zf_l C) P R P K).mem x B})
    (na : Nonempty {x // D.mem x a.thetaRank})
local notation "M" => rt_model_l B nb
local notation "N" => rt_model_l a.thetaRank na

variable {j : (rt_model_l B nb).Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d («M» := rt_model_l B nb) («N» := rt_model_l a.thetaRank na) j)
  (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
  (range : ∀ x, (∃ b, j b = x) ↔ unionK D K x.val)
  (c : (rt_model_l B nb).Models ZFC)
  (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  {p r v ω δ : (rt_model_l B nb).Domain}
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "G" => CollapseTrace.Induced (rt_model_l B nb) (rt_model_l a.thetaRank na) j p
local notation "E" => extension_l (rt_model_l B nb) (ZFC.models_zf_l c) p r p
  (CollapseTrace.Induced (rt_model_l B nb) (rt_model_l a.thetaRank na) j p)

include h pe graph range


variable {W₀ : D.Domain}
theorem CollapsedSide.graph_alternatives (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W₀ P R) (gen : Generic_d D P R P K)
    (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r)
    (full : a.kind = .full → d = e a.delta)
    (count : a.kind = .countable → ∀ x, Seed.Coded M N j δ x) :
    Seed.GraphAlternatives (j := j) (ZF.modelsKP (models_of_elementary pe
      (rt_model_ext_l Z.1 (v_transitive_l I A.middleRank) na) Zc)) c Subtype.val (fun x => e x.val) ω δ v p := by
  exact h.graph_alternatives_of_cover C nb na pe graph range c A
    (fun x hx => generic_covers_internal C A strong up gen hx) cut tower full count

theorem CollapsedSide.graph_upsilon_native (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W₀ P R) (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedOn a I K H Q) (hg : Generic_d D Q S Q H)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r) (g : Generic_d M p r p G)
    (full : a.kind = .full → d = e a.delta)
    (count : a.kind = .countable → ∀ x, Seed.Coded M N j δ x) :
    ∃ (κ : (M).Domain) (m : (E).Domain → (W).Domain) (f : (F).Domain → (W).Domain),
      (j κ).val = a.lamPlusPlus ∧ Rd_entry_d (e a.lamPlusPlus) κ.val π ∧
      Function.Injective m ∧
      (∀ x y, (W).mem y (m x) ↔ ∃ b, (E).mem b x ∧ m b = y) ∧
      (∀ x y, Gval_d M p r p G x y → m y = x.val) ∧
      Function.Injective f ∧
      (∀ x y, (W).mem y (f x) ↔ ∃ b, (F).mem b x ∧ f b = y) ∧
      (∀ x y, Gval_d D Q S Q H x y → f y = e x) ∧
      Seed.Aligned (preserves_zf_l tower.order Zc g) (preserves_zf_l lower.order Z hg)
        m f κ.val := by
  exact h.graph_upsilon_of_cover C nb na pe graph range c A strong
    (fun x hx => generic_covers_internal C A strong up gen hx) up gen ground lower proj hg jp cut
    tower g full count

end UltimateL.CoveringInternal
