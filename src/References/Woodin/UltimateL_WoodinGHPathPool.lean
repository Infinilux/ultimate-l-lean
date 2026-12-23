import UltimateL_WoodinGHPathFilter
import UltimateL_WoodinGHHullCount

/-! Collect a countable interval of sections. Code the interval
by an injection into omega and use empty rows at unused indices.
Only the sections are canonical, not their enumerations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

attribute [local simp] ghHcLiteral_m_freeClosed

include real dc in
set_option maxHeartbeats 2800000 in
theorem gh_path_pool (narrow : M.CardinalLessOrEqual J δ w)
    (each : ∀ c, M.mem c δ → ∃ A, M.CardinalLessOrEqual J A w ∧
      ∀ y, GhThinRead (M:=M) ψ w R z c y → M.mem y A) :
    ∃ D, M.CardinalLessOrEqual J D w ∧ ∀ y c, M.mem y R → M.mem c δ →
      Kh_truth_d z (Kh_counted_d w) ψ (fun i => [y,c].get i) → M.mem y D := by
  obtain ⟨H,inj⟩ := narrow
  obtainₛ C,rows := ⟪A ∈ 𝒫(R) | Formula.satisfies_cardinalLessOrEqual_iff(A,w)⟫ using J
  obtainₛ (point) Q,fn,graph := ⟪i ∈ w ↦ B ∈ C | ∀ y, y ∈ B ↔ y ∈ R ∧
    ∃ c ∈ δ, rd_entry0_sat_l(c,i,H) ∧ ghHcLiteral_sat_l[ψ] (w,z,y,c)⟫ using J
  case value =>
    intro i _
    obtainₛ B,cut := ⟪y ∈ R | ∃ c ∈ δ, rd_entry0_sat_l(c,i,H) ∧
      ghHcLiteral_sat_l[ψ] (w,z,y,c)⟫
    refine ⟨B,(rows B).mpr ⟨fun y h => ((cut y).mp h).1,?_⟩,cut,fun A a =>
      Z.1.eq_of_same_members B A fun y => (cut y).trans (a y).symm⟩
    by_cases hit : ∃ c, Rd_entry_d c i H
    · obtain ⟨c,ci⟩ := hit
      obtain ⟨U,⟨_,count⟩,cov⟩ := each c (inj.1.input_mem_of_pairMember ci)
      have sub : M.MemberSubset B U := by
        intro y yb
        obtain ⟨yr,d,_,di,test⟩ := (cut y).mp yb
        have eq := inj.2 d c i di ci
        subst d
        exact cov y ⟨yr,test⟩
      obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J sub
      exact ZF.exists_compositionInjection Z J inc count
    apply ZF.exists_inclusionInjection Z J
    intro y yb
    obtain ⟨_,c,_,ci,_⟩ := (cut y).mp yb
    exact (hit ⟨c,ci⟩).elim
  obtainₛ D,pick := ⟪y ∈ R | ∃ i B, rd_entry0_sat_l(i,B,Q) ∧ y ∈ B⟫
  have un : Cc_union_d J Q D := by
    intro y
    refine ⟨fun yd => ((pick y).mp yd).2,?_⟩
    rintro ⟨i,B,ib,yb⟩
    have br := ((rows B).mp (fn.output_mem_of_pairMember ib)).1
    exact (pick y).mpr ⟨br _ yb,i,B,ib,yb⟩
  have small := gh_hull_union_countable Z real.1 dc fn (fun A ac => ((rows A).mp ac).2) un
  refine ⟨D,small,?_⟩
  intro y c yr cd test
  obtain ⟨i,iw,ci⟩ := inj.1.2.2 c cd
  obtain ⟨B,_,ib⟩ := fn.2.2 i iw
  exact (un y).mpr ⟨i,B,ib,(((graph i B).mp ib).2 y).mpr ⟨yr,c,cd,ci,test⟩⟩

#print axioms gh_path_pool
end UltimateL.Intro.RankMarker
