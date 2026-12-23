import UltimateL_WoodinGHRichProfile

/-! The competing real, including a digit on which it disagrees,
is chosen before any HC challenge. Equivalently, individual challenges
that defeat each wrong real suffice for an actual presented decoder. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w T q x R y θ I f g : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xr : M.mem x R) (oq : M.IsOrdinal q) (point : GhMovePoint (M:=M) φ T q x)

include real dc cl tt inside xr oq point in
theorem gh_rich_identify
    (unique : ∀ y, M.mem y R → GhRichProfile (M:=M) φ w q y → y = x) :
    ∃ (fixed : Bool) (c : M.Domain), M.IsOrdinal c ∧ M.CardinalLessOrEqual J c w ∧
      GhHcDefines (M:=M) (Kh_form_m.of_formula_l (ghRichTest φ fixed)
        (gh_rich_test_closed φ cl fixed)) w R c x := by
  obtain ⟨fixed,c,oc,sc,ch,param⟩ := gh_rich_param Z real.1 oq
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  exact ⟨fixed,c,oc,sc,gh_rich_defines Z real φ cl fixed dc ch
    (gh_rich_lift Z real.1 dc φ cl fixed tt inside xh ch oq param point)
    (fun y yr h => unique y yr (gh_rich_profile Z φ fixed oq param h))⟩

include real dc cl tt inside xr oq point in
theorem gh_rich_decoder (ad : AD_d J) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (unique : ∀ y, M.mem y R → GhRichProfile (M:=M) φ w q y → y = x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨_,_,oc,sc,defn⟩ := gh_rich_identify Z real dc φ cl tt inside xr oq point unique
  exact gh_hc_truth_decoder Z dc real _ xr oc sc ad th idx defn

include real xr in
theorem gh_rich_digit (yr : M.mem y R) (ne : y ≠ x) :
    ∃ p, M.mem p y ∧ ¬ M.mem p x := by
  apply Classical.byContradiction
  intro no
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  apply ne
  refine Fn0_d.ext_l Z.1 yf (fn0_of_function_l K ((real.2 x).mp xr)) ?_
  intro a aw
  obtain ⟨b,_,p,pair,py⟩ := yf.2.1 a aw
  exact ⟨b,⟨p,pair,py⟩,p,pair,Classical.byContradiction fun px => no ⟨p,py,px⟩⟩

include cl tt inside oq point in
theorem gh_rich_competitor (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ y p, M.mem y R ∧ y ≠ x ∧ M.mem p y ∧ ¬ M.mem p x ∧
      GhRichProfile (M:=M) φ w q y := by
  apply Classical.byContradiction
  intro no
  apply gap.miss
  refine gh_rich_decoder Z gap.real gap.dc φ cl tt inside gap.xr oq point gap.ad gap.theta gap.idx ?_
  intro y yr profile
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,py,px⟩ := gh_rich_digit Z gap.real gap.xr yr ne
  exact no ⟨y,p,yr,ne,py,px,profile⟩

#print axioms gh_rich_identify
#print axioms gh_rich_decoder
#print axioms gh_rich_digit
#print axioms gh_rich_competitor
end UltimateL.Intro.RankMarker
