import UltimateL_WoodinGHThinMap
import UltimateL_WoodinGHTraceHeight
import UltimateL_WoodinGHRelativeDC

/-! Compare HC in HOD of a relative constructible model with HC in
the ambient universe. The trace assumption gives AD inside the
relative model. That model has the same reals as the ambient one. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
variable (cnt : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (tr : V.SatisfiesSentence traceSentence)
variable {w R A S : V.Domain} (real : Baire_d (pairs C) w R)
    (sub : V.MemberSubset A R) (ub : UniversalBaire (M:=V) w R A)
    (s : Seed (M:=V) A R S)
local_alias "L" => relativeModel D S
local_alias "B" => la_model_zf_l S D s.transitive
local_alias "P" => hod_model_l B
local_alias "U" => s.real D

noncomputable def ghThinSeedMap : FullMap P V :=
  (ghHodIncl B).composed ⟨Subtype.val,(la_inner_l D s.transitive).inj,
    (la_inner_l D s.transitive).full⟩

include cnt pc tr real sub ub in
set_option maxHeartbeats 2200000 in
theorem gh_thin_seed :
    ∃ u : P.Domain, P.IsOmega u ∧ u.val.val = w ∧ GhThinMap (ghThinSeedMap C s) u := by
  let j := la_inner_l D s.transitive
  let a : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let i := ghHodIncl B
  let Y := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨v,low⟩ := Wadge.reflect_reals D B j (r:=U) real
  obtain ⟨u,hu⟩ := ZF.exists_omega Y
  have sameV : v = u.val := low.1.eq_l B.1
    (image_omega_kp_l i.map i.inj i.full Y (ZF.modelsKP B) hu)
  subst v
  have eq : w = a.map u.val := real.1.eq_l D.1
    (image_omega_kp_l a.map a.inj a.full B (ZF.modelsKP D) low.1)
  have high : Baire_d (pairs C) (a.map u.val) (a.map U) := eq ▸ real
  have ad := gh_trace_ad V C cnt pc tr real sub ub s
  have dc := gh_relative_dc C real sub s _ low.1
  exact ⟨u,hu,eq.symm,gh_thin_compose Y B i a (gh_thin_hod B hu low ad dc)
    (gh_thin_same_reals B D a low high dc)⟩

#print axioms gh_thin_seed
end UltimateL.Intro.RankMarker
