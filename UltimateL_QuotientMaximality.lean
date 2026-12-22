import UltimateL_ChartReduction

/-! # The actual generic quotient, with the additional high inaccessible cuts. -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro



universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
    {k : Kind} {ω δ V P R κ f b₀ : D.Domain} {J : D.Domain → Prop}
    {n : Nat}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "EJ" => extension_l D (ZFC.models_zf_l C) P R P J

theorem quotient_maximality_with_inaccessibles
    (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (gen : Generic_d D P R P J)
    {X : D.Domain} (tr : D.TransitiveSet X)
    (closed : ∀ p r, D.mem p P → Fn0_d p X r → D.mem r X)
    (en : D.Domain → (EJ).Domain) (inj : Function.Injective en)
    (full : ∀ x y, (EJ).mem y (en x) ↔ ∃ z, D.mem z x ∧ en z = y)
    (ground : ∀ x, Gval_d D P R P J x (en x))
    {A B q L U r u : (EJ).Domain}
    (quot : Fe_quotient_d Z (G:=J) en X A q B L)
    (iso : Wc_iso_d B L U r)
    {f : Ft_rep_m I J} (br : Fe_bounded_d Z X f)
    (coll : Fe_collapse_d Z tower.graph gen en X q r (ft_class_l Z tower.graph gen f) u)
    (κ : D.Domain) {φ : Matrix}
    (box : ∀ t b, Rd_entry_d (M:=D) t b f.graph → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat EJ φ u := by
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order en ground
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  have zE := preserves_zf_l tower.order Z gen
  have chart := Seed.chart_of_quotient Z tower.graph gen zE.1 inj full hH table zE quot iso br coll
  exact chart_maximality_with_inaccessibles C wf enum onto high sc tower gen f.generic tr closed table
    en ground hH chart κ box level

end UltimateL.CoveringInternal
