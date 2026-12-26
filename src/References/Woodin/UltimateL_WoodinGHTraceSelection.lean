import UltimateL_WoodinGHPresentedHits
import UltimateL_WoodinGHTraceReal

/-! Selection in precisely the relative models used by the reflected trace.
Only the original presentation is requested. Its measure pool, all
definability and the real witnesses in HOD are obtained here. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded Pmax UltimateL.Intro.WeakCollapse

def GhTracePresentation : Prop := GhTraced fun {M} Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∃ (φ : Formula 1 2) (cl : φ.FreeClosed) (Y : M.Domain),
        GhPresented Z w.val R θ Y ∧
        Rt_truth_d Y R (ghTraceReal φ cl) (fun i => [x.val,f.val,g.val].get i)

set_option maxHeartbeats 1600000 in
theorem gh_traced_selection : GhTraced fun {M} Z R =>
    ∀ w r : (hod_model_l Z).Domain,
      Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z)))) w r →
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
      ∀ x f g : M.Domain, (∀ j, M.mem ([x,f,g].get j) R) → (∀ j, Od_d ([x,f,g].get j)) →
      ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∀ (φ : Rt_form_m 3) Y, GhPresented Z w.val R θ Y →
        Rt_truth_d Y R φ (fun i => [x,f,g].get i) →
        GhHitsConclusion Z r w.val R θ φ (fun i => [x,f,g].get i) := by
  intro V C cnt pc tr ω R A S real sub ub t B w r lower up x f g vr vo θ th φ Y pres yes
  let L := relativeModel B S
  let Z := la_model_zf_l S B t.transitive
  let U := t.real B
  let a : L.Domain := ⟨A,t.contains_left B⟩
  have j := la_inner_l B t.transitive
  have ad := gh_trace_ad V C cnt pc tr real sub ub t
  obtain ⟨s,hs⟩ := seed_exists Z a U
  have all : ∀ x : L.Domain, La_d s x := by
    have eqs : s.val = S := (hs.image B Z j).unique B t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l B)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l B t.transitive
  have au : L.MemberSubset a U := fun x hx => sub x.val hx
  have dc := gh_relative_dc C real sub t _ up.1
  have mn := gh_minimum_in_of_trace C cnt pc tr real sub ub t w.val
  obtain ⟨P,pt,I,F,tab,h,read⟩ := pres
  obtain ⟨V',fn⟩ := h.1
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z up au hs all th tab
    (fun T => mn T up) ad dc pt fn h.2.1
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z up.1 od (fun z hz => (each z hz).2) th gf onto
  have num : GhNumbered Z θ D := ⟨od,β,bt,H,oh,bij⟩
  have oi := gh_words_od Z up.1 (od_ordinal_l Z (up.1.isOrdinal (ZF.modelsKP Z))) tab
  obtain ⟨X,ox,fam⟩ := gh_family Z up.1 (th.1.mem pt) oi od
  exact gh_select_with_hits Z lower up ad dc th pt tab ox fam num (x := x) (f := f) (g := g)
    vr vo φ (gh_in_family Z fam h pool) read yes

#print axioms gh_traced_selection
end UltimateL.Intro.RankMarker
