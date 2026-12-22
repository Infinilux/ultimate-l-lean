import UltimateL_PrelimNamedUpsilon
import UltimateL_PrelimNamedLabels
import UltimateL_NamedChartEvaluation

/-! # Evaluating a named representative in V[K] for both named towers -/
namespace UltimateL.CoveringInternal.NamedStart
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing

universe u
variable {D : Structure.{u}} {a : Parameters D}
  {P R κ b : D.Domain} {K : D.Domain → Prop}
  {C : D.Models ZFC} (s : NamedStart C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.z.c))
local notation "W" => extension_l D (ZFC.models_zf_l C) P R P K
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)
local notation "F" => ft_structure_l (ZFC.models_zf_l s.z.c) (Tower.graph s.z.tower) s.z.g
variable (A : a.Data (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.delta)

local notation "n" => ZF.modelsKP (models_of_elementary s.z.pe
  (rt_model_ext_l (And.left (ZFC.models_zf_l C))
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (Parameters.RankData.middleRank (Parameters.Data.toRankData A))) s.z.na)
  (ZFC.models_zf_l s.z.c))


include A sc

theorem read_chart (X T : (Mc).Domain)
    (tr : D.TransitiveSet (s.z.j X).val)
    (closed : ∀ p f, D.mem p a.tower → Fn0_d p (s.z.j X).val f → D.mem f (s.z.j X).val)
    {Y D' : D.Domain}
    (table : Fe_table_d false (s.z.j X).val a.tower (s.z.j X).val Y D' (s.z.j T).val)
    {e : (Mc).Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ z, (Mc).mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d Mc s.z.p s.z.r s.z.p G x (e x))
    {H B C₀ q U k u : (E).Domain}
    (hH : ∀ y, (E).mem y H ↔ ∃ b, G b ∧ e b = y)
    (chart : Chart (e X) H (e T) (e s.f) B C₀ q U k u) :
    ∃ t b, Rd_entry_d (M := D) t b a.f ∧ s.z.m u = s.z.e b := by
  have strong := (inaccessible C sc).2.1
  have branches := s.z.h.graph_alternatives C s.z.nb s.z.na s.z.pe s.z.graph s.z.range s.z.c
    A strong s.side s.gen s.z.cut s.z.tower s.z.full (fun cnt =>
      Seed.named_coded_of_label C s.z.na s.z.pe n s.z.range s.side s.gen s.z.cut A
        (fun _ _ xt xp => lemma_2_12_internal C A strong s.side xt xp)
        (MeasureStep.internal_can_label C A sc s.side cnt))
  exact s.read_chart_of_branches A sc branches X T tr closed table inj full ground hH chart

end UltimateL.CoveringInternal.NamedStart
