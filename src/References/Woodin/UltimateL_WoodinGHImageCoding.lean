import UltimateL_WoodinGHImageInterpreter

/-! Weak coding with a KP-resident chart. The norm on pairs and the
final one-bit decoder are also bounded relations of the same model. -/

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

variable (ad : AD_d J) (ord : M.IsOrdinal (e.map θ))
    (fn : ∀ x i j, Rd_entry_d x i (e.map F) → Rd_entry_d x j (e.map F) → i = j)
    (surj : ∀ i, M.mem i (e.map θ) → ∃ x, M.mem x (e.map R) ∧ Rd_entry_d x i (e.map F))

include k real ad ord fn surj in
theorem gh_image_moschovakis :
    ∃ U : L.Domain, ∀ A, (∀ i, M.mem i (e.map θ) →
      ∃ x, M.mem x (e.map R) ∧ M.mem x A ∧ Rd_entry_d x i (e.map F)) →
      GhCoverGoal (M := M) (e.map R) (e.map θ) (e.map F) (e.map U) A := by
  obtain ⟨P,resp⟩ := gh_image_responses Z k e real
  obtain ⟨a,b,t,u,tags⟩ := gh_image_tags Z e real
  obtain ⟨U,prog⟩ := gh_image_interpreter Z k e real tags θ F P
  have ops := gh_program_ops Z real tags resp prog ord fn surj
  exact ⟨U,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

set_predicate GhFixedNorm / ghFixedNorm_m (w R l h F r i) in M :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhFixedSplit(w,l,h,r,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫

theorem ghFixedNorm_delta {n} (w R l h F r i : Term n) :
    (ghFixedNorm_m w R l h F r i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghFixedSplit_delta ..) (rd_entry0_delta_l ..)))

include k real in
theorem gh_image_norm (θ F : L.Domain) :
    ∃ G : L.Domain, ∀ r i, Rd_entry_d r i (e.map G) ↔
      M.mem r (e.map R) ∧ M.mem i (e.map θ) ∧
      ∃ x, M.mem x (e.map R) ∧ ∃ y, M.mem y (e.map R) ∧
        GhSplit Z (e.map w) r x y ∧ Rd_entry_d x i (e.map F) := by
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e real
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghFixedNorm_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghFixedNorm_delta .. }
  let ρ : Env L 5 := ⟨fun i => [w,R,l,h,F].get i,fun _ => w⟩
  obtain ⟨G,cut⟩ := gh_image_relation Z k e φ ρ R θ
  have read r i : Rd_entry_d r i (e.map G) ↔ M.mem r (e.map R) ∧ M.mem i (e.map θ) ∧
      GhFixedNorm (e.map w) (e.map R) (e.map l) (e.map h) (e.map F) r i := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedNorm_sat_l Z.1]
    rfl
  refine ⟨G,fun r i => (read r i).trans (and_congr_right fun rr =>
    and_congr_right fun _ => ?_)⟩
  exact exists_congr fun _ => and_congr_right fun xr =>
    exists_congr fun _ => and_congr_right fun yr =>
      and_congr (gh_fixed_split Z real clock rr xr yr) Iff.rfl

set_predicate GhFixedDecoder / ghFixedDecoder_m (w R l h U a p x) in M :=
  ⟪∃ r ∈ R, GhFixedSplit(w,l,h,r,x,a) ∧ rd_entry0_sat_l(p,r,U)⟫

theorem ghFixedDecoder_delta {n} (w R l h U a p x : Term n) :
    (ghFixedDecoder_m w R l h U a p x).IsDelta0 :=
  .existsMem _ (.conj (ghFixedSplit_delta ..) (rd_entry0_delta_l ..))

include k real in
theorem gh_image_decoder (U : L.Domain) {a : L.Domain} (ar : M.mem (e.map a) (e.map R)) :
    ∃ V : L.Domain, ∀ p x, Rd_entry_d p x (e.map V) ↔
      M.mem p (e.map R) ∧ M.mem x (e.map R) ∧
      GhChoiceRow Z (e.map w) (e.map R) (e.map U) p x (e.map a) := by
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e real
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ghFixedDecoder_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ ghFixedDecoder_delta .. }
  let ρ : Env L 6 := ⟨fun i => [w,R,l,h,U,a].get i,fun _ => w⟩
  obtain ⟨V,cut⟩ := gh_image_relation Z k e φ ρ R R
  have read p x : Rd_entry_d p x (e.map V) ↔ M.mem p (e.map R) ∧ M.mem x (e.map R) ∧
      GhFixedDecoder (e.map w) (e.map R) (e.map l) (e.map h) (e.map U) (e.map a) p x := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedDecoder_sat_l Z.1]
    rfl
  refine ⟨V,fun p x => (read p x).trans (and_congr_right fun _ =>
    and_congr_right fun xr => ?_)⟩
  exact exists_congr fun _ => and_congr_right fun rr =>
    and_congr (gh_fixed_split Z real clock rr xr ar) Iff.rfl

#print axioms gh_image_moschovakis
#print axioms ghFixedNorm_delta
#print axioms gh_image_norm
#print axioms ghFixedDecoder_delta
#print axioms gh_image_decoder
end UltimateL.Intro.RankMarker
