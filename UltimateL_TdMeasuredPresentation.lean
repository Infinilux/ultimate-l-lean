import UltimateL_TdProjectionOfBaseHit
import UltimateL_TdSupportedTree
import UltimateL_SteelRecodedComplement
import YesMetaZFC.SetTheory.Card.CountablePair

/-! Use the same pool and the same positive tree for all reals in the
representation. The remaining positive input is measure-one membership
in the canonical base preimage. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Intro

universe u
variable {M : Structure.{u}}

section Presentation
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => pairs CM

/-- Starting from one complete representation and a sound positive
tree, use one common finite-orbit pool for the whole real space. -/
theorem measured_presentation_of_base_preimages
    {w R A κ Q F D : M.Domain}
    (real : Baire_d I w R)
    (d : RQNodeData (M := M) w R A κ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ)
    (pair : M.IsCartesianProduct I Q w d.X)
    (words : Fseq_space_d I w Q F)
    (sound : ∀ x, Fn0_d (M := M) w w x → Tp_projection_d I w w Q F D x → M.mem x A)
    (base : ∀ (x : M.Domain), M.mem x R → M.mem x A →
      ∀ (m : InternalLabelMaps (M := M) d) (tw : InternalRealTower (M := M) d m x),
      ∀ W, M.IsSequenceOfLength I W w →
      (∀ k sk gk gsk, M.mem k w → M.mem sk w → M.SuccessorOf sk k →
        IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
        ∀ a v, Rd_entry_d (M := M) a v gsk ↔
          M.mem a d.X ∧ ∃ y r, Rd_entry_d (M := M) a y d.p ∧
            Rd_entry_d (M := M) y r gk ∧ OrbitSnoc_d (ZF.modelsKP Z) k r a v) →
      ∀ n s g Xn μ,
        M.mem n w → Rd_entry_d n s tw.prefixGraph → IsOrbitSlice_d d.X W n g →
        Rq_words_d n d.X Xn → Rd_entry_d n μ tw.towerGraph →
        ∃ R_hit,
          (∀ a, M.mem a R_hit ↔ M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧ M.mem R_hit μ) :
    ∃ U_t,
      M.CardinalLessOrEqual I U_t w ∧
      RQOrbitPoolData (M := M) (ω := w) (P := d.X) (U_t := U_t) d ∧
      (∀ x, Fn0_d (M := M) w w x → (M.mem x A ↔ Td_measured_projection_d w d.X Q D U_t x)) ∧
      (∀ x, Fn0_d (M := M) w w x → (Tp_projection_d I w w Q F D x ↔ M.mem x A)) := by
  let K := ZF.modelsKP Z
  obtain ⟨S,W,space,seq,slices,_,step⟩ := internal_orbit_family_exists Z real.1 d.projection
  have step' k sk gk gsk (hk : M.mem k w) (hsk : M.mem sk w) (succ : M.SuccessorOf sk k)
      (h₀ : IsOrbitSlice_d d.X W k gk) (h₁ : IsOrbitSlice_d d.X W sk gsk) :=
    step k sk gk gsk hk hsk succ h₀.1 h₁.1
  obtain ⟨r,ident⟩ := ZF.exists_identityBijection Z I w
  have hr : M.mem r R := (real.2 r).mpr ident.1.1
  obtain ⟨m⟩ := d.buildInternalLabelMaps Z
  obtain ⟨initial⟩ := m.buildRealTower Z real d hr
  obtain ⟨Idx,U_t,π,_,_,_,idx,_,_,fnπ,rows₀,onto₀,_,_,_,_,_,_,pool⟩ :=
    initial.buildTdTower_from_orbit Z real.1 real d m hr space seq slices step
  have idxSmall := ZF.countable_product_l I Z real.1
    (show M.CardinalLessOrEqual I w w from ⟨r,ident.1⟩) ⟨r,ident.1⟩ idx
  have small := pool_small_of_surjection Z CM idxSmall fnπ onto₀
  have positive (x : M.Domain) (fx : Fn0_d (M := M) w w x) (ha : M.mem x A) :
      Td_measured_projection_d w d.X Q D U_t x := by
    have hx := (real.2 x).mpr (fn0_function_l K fx)
    obtain ⟨tw⟩ := m.buildRealTower Z real d hx
    obtain ⟨J,V,ρ,_,N,_,prod,_,_,fnρ,rows₁,onto₁,_,_,fnN,rows,_,coh,_⟩ :=
      tw.buildTdTower_from_orbit Z real.1 real d m hx space seq slices step
    have eqJ := Z.1.eq_of_same_members J Idx fun a => (prod a).trans (idx a).symm
    have sameIndex : Fn0_d (M := M) J V ρ := fnρ
    rw [eqJ] at sameIndex rows₁ onto₁
    have same := orbit_pool_eq Z seq d.measureGraph fnπ sameIndex rows₀ rows₁ onto₀ onto₁
    subst V
    have tower := tw.measureTower_of_pushforward_rows Z oκ wκ fnN coh rows
    obtain ⟨θ,hartogs⟩ := ZF.exists_hartogsNumber Z I S
    have complete := rq_thread_complete_of_mem_A_pullback Z CM real.1 space hartogs.1
      (hartogs.not_cardinalLessOrEqual K) tower tw seq slices step' rows hx ha
    have sections := (tw.sections_iff_buildTdTower_base_preimage Z
      (Q := Q) (D := D) seq fnN rows).mpr (base x hx ha m tw W seq step')
    exact ⟨N,fnN,sections,coh,complete⟩
  have branch x (fx : Fn0_d (M := M) w w x) (h : Td_measured_projection_d w d.X Q D U_t x) :=
    h.branch_l Z CM real.1 pair words fx
  exact ⟨U_t,small,pool,fun x fx => ⟨positive x fx,fun h => sound x fx (branch x fx h)⟩,
    fun x fx => ⟨sound x fx,fun ha => branch x fx (positive x fx ha)⟩⟩

end Presentation

#print axioms measured_presentation_of_base_preimages
end UltimateL.Sealing.Measure
