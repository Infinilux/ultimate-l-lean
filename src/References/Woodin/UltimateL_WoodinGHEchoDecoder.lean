import UltimateL_WoodinGHEchoPlay
import UltimateL_WoodinGHRichDecoder

/-! Separating all rivals by the two-stage test yields one countable ordinal decoder. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w H T q x R y θ I f g : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xr : M.mem x R) (oq : M.IsOrdinal q) (point : GhMovePoint (M:=M) φ T q x)

include real dc cl tt inside xr oq point in
theorem gh_echo_identify
    (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (unique : ∀ y, M.mem y R → GhEchoPlay Z (ghRichAt φ cl) H w q y → y = x) :
    ∃ (fixed : Bool) (c : M.Domain), M.IsOrdinal c ∧ M.CardinalLessOrEqual J c w ∧
      GhHcDefines (M:=M) (Kh_form_m.of_formula_l (ghEchoTest φ fixed)
        (gh_echo_test_closed φ cl fixed)) w R c x := by
  obtain ⟨fixed,c,oc,sc,ch,param⟩ := gh_rich_param Z real.1 oq
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  have get := gh_echo_trial Z real.1 dc φ cl fixed tt inside xh ch oq param point
  refine ⟨fixed,c,oc,sc,?_⟩
  intro y yr
  exact (gh_echo_read_hc Z dc φ cl fixed real hc yr ch).trans
    ⟨fun h => unique y yr (gh_echo_play Z real.1 φ cl fixed hc oq param h),fun h => h.symm ▸ get⟩

include real dc cl tt inside xr oq point in
theorem gh_echo_decoder (ad : AD_d J) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (unique : ∀ y, M.mem y R → GhEchoPlay Z (ghRichAt φ cl) H w q y → y = x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨_,_,oc,sc,defn⟩ := gh_echo_identify Z real dc φ cl tt inside xr oq point hc unique
  exact gh_hc_truth_decoder Z dc real _ xr oc sc ad th idx defn

#print axioms gh_echo_identify
#print axioms gh_echo_decoder
end UltimateL.Intro.RankMarker
