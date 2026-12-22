import UltimateL_WoodinGHCommonProfile

/-! Every short sequence of subsets of κ has a simultaneous decision
on a single member of the original HOD ultrafilter. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

open InnerModel.Relative

def GhRowDecision (κ U : M.Domain) : Prop :=
  ∀ μ, M.mem μ κ → ∀ F, M.IsSetFunction J F →
    ∃ D, M.mem D U ∧ ∀ i j, M.mem i D → M.mem j D → ∀ l, M.mem l μ →
      ∀ X, Rd_entry_d l X F → (M.mem i X ↔ M.mem j X)

variable {κ U θ : H.Domain} {ω R A S : M.Domain}
    (ord : H.IsOrdinal κ) (ultra : Maximal_d (ℳ := H) κ U) (cc : Ed_complete_d κ κ U)
    (th : Theta J R θ.val) (tk : H.mem θ κ)
    (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (minimum : ∀ T, Fseq_space_d J ω ω T → GhDegreeMinimum Z R T)

include ord ultra cc th tk real sub seed all minimum in
theorem gh_hod_row_decision : GhRowDecision Z κ.val U.val := by
  obtain ⟨b,h,od⟩ := gh_od_basis Z real
  have eq := h.reals.1.eq_l Z.1 real.1
  have mn := minimum b.T (eq ▸ h.finite)
  obtain ⟨α,oa,tag⟩ := gh_degree_exists Z mn sub
  obtain ⟨Y,yo,ay,_,cover⟩ := gh_degree_class Z h.reals h.finite oa sub tag
  let e := ghHodIncl Z
  intro μ mk F fn
  obtain ⟨m,hk,rfl⟩ := (e.full κ μ).mp mk
  obtain ⟨q,r,oq,rr,val⟩ := gh_one_real_parameter Z real sub seed (all F)
  obtain ⟨D,du,agree⟩ := gh_common_profile Z ord ultra cc th tk h od mn yo ay cover oq hk
  refine ⟨D.val,du,?_⟩
  intro i j id jd l lm X lx
  have test x : GhProfile Z q l A r x ↔ M.mem x X := by
    refine ⟨?_,fun hx => ⟨F,X,val,lx,hx⟩⟩
    rintro ⟨G,B,v,lb,xb⟩
    obtain rfl := gh_read_value_unique Z val v
    obtain rfl := fn.2 _ _ _ lx lb
    exact xb
  exact (test i).symm.trans ((agree i j id jd l lm A ay r rr).trans (test j))

#print axioms gh_hod_row_decision
end UltimateL.Intro.RankMarker
