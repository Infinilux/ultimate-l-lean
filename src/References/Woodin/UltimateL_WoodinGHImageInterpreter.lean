import UltimateL_WoodinGHFixedInstructions

/-! Assemble the real interpreter in KP before specifying any ambient payoff. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)
variable {w R θ F : L.Domain} (real : Baire_d J (e.map w) (e.map R))

include real in
theorem gh_image_clock :
    ∃ l h : L.Domain, GhDigits Z (e.map w) (e.map l) (e.map h) := by
  obtain ⟨l,h,clock⟩ := gh_clock_exists Z real.1
  obtain ⟨i,_,rfl⟩ := (e.full R l).mp ((real.2 _).mpr clock.turns.left.1)
  obtain ⟨j,_,rfl⟩ := (e.full R h).mp ((real.2 _).mpr clock.turns.right.1)
  exact ⟨i,j,clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩

include real in
theorem gh_image_tags :
    ∃ a b t u : L.Domain, GhTags (M := M) (e.map R) (e.map a) (e.map b) (e.map t) (e.map u) := by
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨a',_,rfl⟩ := (e.full R a).mp tags.ar
  obtain ⟨b',_,rfl⟩ := (e.full R b).mp tags.br
  obtain ⟨t',_,rfl⟩ := (e.full R t).mp tags.tr
  obtain ⟨u',_,rfl⟩ := (e.full R u).mp tags.ur
  exact ⟨a',b',t',u',tags⟩

include k real in
theorem gh_image_interpreter {a b t u : L.Domain}
    (tags : GhTags (M := M) (e.map R) (e.map a) (e.map b) (e.map t) (e.map u))
    (θ F P : L.Domain) :
    ∃ U : L.Domain, GhPrograms Z (e.map w) (e.map R) (e.map θ) (e.map F)
      (e.map P) (e.map a) (e.map b) (e.map t) (e.map u) (e.map U) := by
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e real
  obtain ⟨Q,prod⟩ := gh_image_product Z k e R
  let ψ : Delta0BinarySchema 5 := {
    code := closedₛ ghFixedEmit_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghFixedEmit_delta .. }
  let ρ : Env L 5 := ⟨fun i => [w,R,l,h,a].get i,fun _ => w⟩
  obtain ⟨D,cut⟩ := gh_image_relation Z k e ψ ρ R R
  have emit p y : Rd_entry_d p y (e.map D) ↔ M.mem p (e.map R) ∧ M.mem y (e.map R) ∧
      GhFixedEmit (e.map w) (e.map R) (e.map l) (e.map h) (e.map a) p y := by
    rw [cut]
    simp only [schema_eval,ψ,ghFixedEmit_sat_l Z.1]
    rfl
  let φ : Delta0BinarySchema 12 := {
    code := closedₛ ghFixedGo_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest
    delta0 := deltaₛ ghFixedGo_delta .. }
  let ρ : Env L 12 := ⟨fun i => [w,R,l,h,Q,θ,F,P,a,b,t,u].get i,fun _ => w⟩
  obtain ⟨E,cut⟩ := gh_image_relation Z k e φ ρ R R
  have go p q : Rd_entry_d p q (e.map E) ↔ M.mem p (e.map R) ∧ M.mem q (e.map R) ∧
      GhFixedGo (e.map w) (e.map R) (e.map l) (e.map h) (e.map Q) (e.map θ) (e.map F) (e.map P) (e.map a) (e.map b) (e.map t) (e.map u) p q := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedGo_sat_l Z.1]
    rfl
  obtain ⟨U,rows⟩ := gh_image_rows Z k e real D E
  refine ⟨U,fun p y pr yr => (rows p y pr yr).trans (or_congr ?_ ?_)⟩
  · rw [emit,and_iff_right pr,and_iff_right yr]
    exact gh_fixed_emit Z real clock tags.ar pr yr
  · refine exists_congr fun q => and_congr_right fun qr => and_congr ?_ Iff.rfl
    rw [go,and_iff_right pr,and_iff_right qr]
    exact gh_fixed_go Z real clock prod tags pr qr

#print axioms gh_image_clock
#print axioms gh_image_tags
#print axioms gh_image_interpreter
end UltimateL.Intro.RankMarker
