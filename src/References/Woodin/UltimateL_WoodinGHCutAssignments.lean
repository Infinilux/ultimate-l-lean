import UltimateL_WoodinGHCutBounded

/-! Recover the original relative assignment space by bounded separation,
including in non-well-founded ambient models. Countable bounds are taken in
the ambient model and the function space is always relative to Y. -/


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

variable {E α ν f : M.Domain}

theorem gh_cut_function_inside (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (wa : M.mem w α) (lim : M.IsLimitOrdinal α)
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (rank : Vr_d Y α X)
    (fy : M.mem f Y) (ff : M.IsSetFunctionFromTo J f w X) : M.mem f X := by
  obtain ⟨V,vx,bound⟩ := gh_cut_sequence_bound Z cf wn wa lim ty xy rank ff
  apply rank.relation_mem_l ty xy lim (rank.ordinal_subset_l Z ty xy w wa) vx fy
  intro p pf
  obtain ⟨i,y,pair⟩ := ff.1.1 p pf
  have iy : Rd_entry_d i y f := ⟨p,pair,pf⟩
  exact ⟨i,ff.input_mem_of_pairMember iy,y,bound i y iy,pair⟩

theorem gh_cut_assignments (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (wa : M.mem w α) (lim : M.IsLimitOrdinal α)
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (rank : Vr_d Y α X)
    (ey : M.mem E Y) (space : ∀ f, M.mem f Y → (M.mem f E ↔ M.IsSetFunctionFromTo J f w X))
    (lb : M.IsLimitOrdinal b) (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (xc : M.mem X C) : M.mem E C := by
  have wx := rank.ordinal_subset_l Z ty xy w wa
  have wc := ja_transitive_l S P₀ tr lev.2 X xc w wx
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ fn0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [w,X].get i,fun _ => w⟩
  obtain ⟨G,gc,cut⟩ := plain_jensen_limit_separation Z lb tr lev xc ψ ρ
    (Fin.cases wc (Fin.cases xc (fun i => i.elim0)))
  have eq : G = E := by
    apply Z.1.eq_of_same_members
    intro f
    have val : M.mem f G ↔ M.mem f X ∧ Fn0_d w X f := by
      rw [cut]
      simp only [ψ,schema_eval,fn0_sat_l Z.1]
      rfl
    rw [val]
    constructor
    · rintro ⟨fx,fn⟩
      exact (space f (ty X xy f fx)).mpr (fn0_function_l K fn)
    intro fe
    have fy := ty E ey f fe
    have ff := (space f fy).mp fe
    exact ⟨gh_cut_function_inside Z cf wn wa lim ty xy rank fy ff,fn0_of_function_l K ff⟩
  exact eq ▸ gc

#print axioms gh_cut_function_inside
#print axioms gh_cut_assignments
end UltimateL.Intro.RankMarker
