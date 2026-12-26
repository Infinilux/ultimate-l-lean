import UltimateL_WoodinGHNameContinuity

/-! Composition and closed graph in both orientations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R C : M.Domain} (real : Baire_d J w R) {f g : M.Domain → M.Domain}

include real in
theorem gh_stable_comp (a : GhStable (M := M) w f) (b : GhRealName (M := M) w g) :
    GhStable (M := M) w (f ∘ g) := by
  intro x xf d
  obtain ⟨n,nw,step⟩ := a _ (b.2.2 x xf) d
  obtain ⟨m,mw,h⟩ := gh_name_continuous Z real b xf n nw
  exact ⟨m,mw,fun y yf near => step _ (b.2.2 y yf) (h y yf near)⟩

include real in
theorem gh_name_comp (a : GhName (M := M) w C f) (b : GhRealName (M := M) w g) :
    GhName (M := M) w C (f ∘ g) :=
  ⟨gh_reading_comp Z real a.1 b,gh_stable_comp Z real a.2.1 b,fun x xf => a.2.2 _ (b.2.2 x xf)⟩

include real in
theorem gh_real_comp (a : GhRealName (M := M) w f) (b : GhRealName (M := M) w g) :
    GhRealName (M := M) w (f ∘ g) :=
  ⟨gh_reading_comp Z real a.1 b,gh_stable_comp Z real a.2.1 b,fun x xf => a.2.2 _ (b.2.2 x xf)⟩

include Z in
theorem gh_graph_closed (hw : M.IsOmega w) (a : GhStable (M := M) w f) :
    GhPairClosed (M := M) w (fun x y => y = f x) := by
  intro x y xf yf h
  apply Z.1.eq_of_same_members
  intro d
  obtain ⟨m,mw,left⟩ := a x xf d
  obtain ⟨n,nw,right⟩ := gh_stable_id Z hw y yf d
  obtain ⟨k,kw,mk,nk⟩ := gh_max_nat Z (hw.isOrdinal K) mw nw
  obtain ⟨u,v,uf,vf,p,q,eq⟩ := h k kw
  exact (right v vf (gh_near_down nk q)).trans
    (eq.symm ▸ (left u uf (gh_near_down mk p)).symm : M.mem d v ↔ M.mem d (f x))

include real in
theorem gh_inverse_guard {I : M.Domain} (idx : Fseq_space_d J w w I)
    (a : GhRealName (M := M) w f) :
    ∃ B, Od_d B ∧ ∀ x y, Fn0_d w w x → Fn0_d w w y →
      (GhClosedPair (M := M) w B x y ↔ x = f y) := by
  obtain ⟨G,og,read⟩ := a.1
  let φ : BinarySchema 1 := ⟨closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 1 := ⟨fun _ => G,fun _ => w⟩
  obtain ⟨H,oh,rd⟩ := gh_od_relation Z φ real.1 ρ (fun x y => Rd_entry_d y x G) (by
    intro x y
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl) (gh_baire_od Z real) (fun _ => og)
  refine gh_closed_test Z real idx oh ?_ ?_
  · intro x y xf yf
    exact (rd x y).trans ⟨fun h => (read y yf x).mp h.2.2,fun e =>
      ⟨(real.2 x).mpr (fn0_function_l K xf),(real.2 y).mpr (fn0_function_l K yf),
        (read y yf x).mpr e⟩⟩
  · intro x y xf yf h
    apply gh_graph_closed Z real.1 a.2.1 y x yf xf
    intro n nw
    obtain ⟨u,v,uf,vf,p,q,eq⟩ := h n nw
    exact ⟨v,u,vf,uf,q,p,eq⟩

#print axioms gh_stable_comp
#print axioms gh_name_comp
#print axioms gh_real_comp
#print axioms gh_graph_closed
#print axioms gh_inverse_guard
end UltimateL.Intro.RankMarker
