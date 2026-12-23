import UltimateL_WoodinGHHullCount
import UltimateL_WoodinGHOmegaOneJensen

/-! Regularity of the internal first uncountable ordinal from DC.
Pad a purported short cofinal map and count its union. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

include Z hw in
theorem gh_hull_omega_lt (hart : M.IsHartogsNumber J κ w) : M.mem w κ := by
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  exact (hart.2 w (hw.isOrdinal K)).mpr ⟨id,inj⟩

theorem gh_hull_pad (wk : M.mem w κ)
    (small : M.CardinalLessOrEqual J a w) (fn : M.IsSetFunctionFromTo J F a κ) :
    ∃ Q, M.IsSetFunctionFromTo J Q w κ ∧
      ∀ i x, Rd_entry_d i x F → ∃ j, Rd_entry_d j x Q := by
  obtain ⟨L,lf,inj⟩ := small
  obtainₛ (point) Q,qf,read := ⟪j ∈ w ↦ x ∈ κ |
    (∃ i ∈ a, rd_entry0_sat_l(i,j,L) ∧ rd_entry0_sat_l(i,x,F)) ∨
      ((∀ i ∈ a, ¬ rd_entry0_sat_l(i,j,L)) ∧ GhEqual(x,w))⟫ using J
  case value =>
    intro j _
    by_cases ex : ∃ i, M.mem i a ∧ Rd_entry_d i j L
    · obtain ⟨i,ia,ij⟩ := ex
      obtain ⟨x,xk,ix⟩ := fn.2.2 i ia
      refine ⟨x,xk,.inl ⟨i,ia,ij,ix⟩,?_⟩
      rintro y (⟨k,_,kj,ky⟩|⟨h,_⟩)
      · obtain rfl := inj i k j ij kj
        exact fn.1.2 i x y ix ky
      exact (h i ia ij).elim
    refine ⟨w,wk,.inr ⟨fun i ia ij => ex ⟨i,ia,ij⟩,rfl⟩,?_⟩
    rintro y (⟨i,ia,ij,_⟩|⟨_,eq⟩)
    · exact (ex ⟨i,ia,ij⟩).elim
    exact eq.symm
  refine ⟨Q,qf,?_⟩
  intro i x ix
  have ia := fn.input_mem_of_pairMember ix
  obtain ⟨j,jw,ij⟩ := lf.2.2 i ia
  exact ⟨j,(read j x).mpr ⟨jw,.inl ⟨i,ia,ij,ix⟩⟩⟩

include hw dc in
theorem gh_hull_omega_regular (hart : M.IsHartogsNumber J κ w) :
    M.IsRegularCardinal J κ := by
  have lim := co_hartogs_omega_limit_l K hw hart
  refine ⟨hart.isCardinal Z J,lim.hasCofinalOrdinalSequence_self Z J,?_⟩
  rintro a ⟨f,cf⟩
  rcases KP.ordinal_trichotomy_l K hart.1 cf.2.1.1.1.1 with eq|lt|ak
  · exact .inl eq
  · exact .inr lt
  have small (i) (ik : M.mem i κ) := (hart.2 i (hart.1.mem ik)).mp ik
  obtain ⟨Q,fn,pad⟩ := gh_hull_pad Z (gh_hull_omega_lt Z hw hart) (small a ak)
    cf.isSetFunctionFromTo
  have un : Cc_union_d J Q κ := by
    intro x
    constructor
    · intro xk
      obtain ⟨Y,ran,h⟩ := cf.2.2.1.2.2
      obtain ⟨v,vy,xv⟩ := (h x).mp xk
      obtain ⟨i,iv⟩ := (ran v).mp vy
      obtain ⟨j,jv⟩ := pad i v iv
      exact ⟨j,v,jv,xv⟩
    rintro ⟨_,v,jv,xv⟩
    exact hart.1.transitive v (fn.output_mem_of_pairMember jv) x xv
  have count := gh_hull_union_countable Z hw dc fn small un
  exact (KP.mem_irrefl_d K κ ((hart.2 κ hart.1).mpr count)).elim

#print axioms gh_hull_omega_lt
#print axioms gh_hull_pad
#print axioms gh_hull_omega_regular
end UltimateL.Intro.RankMarker
