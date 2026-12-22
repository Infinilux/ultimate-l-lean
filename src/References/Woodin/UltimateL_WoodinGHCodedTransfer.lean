import UltimateL_WoodinGHBoundedCoding

/-! Derive the ambient tests of GH 9.2 directly from a norm and AD. -/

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

include k real ad ord fn surj

theorem gh_coded_powerset_ad {D h : L.Domain}
    (hf : L.IsSetInjectionFromTo (kp_pair_l k) h D θ) :
    ∃ P : L.Domain, L.IsPowerSetOf P D ∧ M.IsPowerSetOf (e.map P) (e.map D) := by
  obtain ⟨_,codes⟩ := gh_bounded_coding Z k e real ad ord fn surj
  exact gh_actual_coded_carrier_powerset_of_norm k Z e hf codes

theorem gh_coded_measure_ad {p n U κ : M.Domain} (row : GHCodedMeasureRow k e p n U κ θ) :
    ∃ D, Rq_words_d n p D ∧ Maximal_d (ℳ := M) D U ∧ Ed_complete_d κ D U := by
  obtain ⟨_,codes⟩ := gh_bounded_coding Z k e real ad ord fn surj
  exact row.ambient Z k e codes

theorem gh_coded_thread_ad {ω p N : M.Domain} (thread : GHCodedPrefixThread k e ω p N θ) :
    Rq_thread_complete_d ω p N := by
  obtain ⟨_,codes⟩ := gh_bounded_coding Z k e real ad ord fn surj
  exact thread.ambient Z k e codes

#print axioms gh_coded_powerset_ad
#print axioms gh_coded_measure_ad
#print axioms gh_coded_thread_ad
end UltimateL.Intro.RankMarker
