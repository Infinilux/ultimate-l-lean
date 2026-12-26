import UltimateL_WoodinGHShortSpace

/-! A lower level containing X and omega supplies a small space closed
under all updates. It is defined by bounded separation at the cut. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

include real wk reg seed ju in
set_option maxHeartbeats 1600000 in
theorem gh_short_slice (xu : M.mem X U) (ex : M.mem e X) (nw : M.mem n w)
    (par : M.IsSetFunctionFromTo J s n X) (fill : Senv_fill_d J w e n s u) :
    ∃ D, M.mem D U ∧ GhStableSpace Z w X D ∧ M.mem u D := by
  have hw := real.1
  have tr := seed.transitive
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨i,ik,V,jv,xv⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 X).mp xu
  obtain ⟨d,dk,id',wd,B,jb,tb,rb,sub⟩ := gh_club_larger Z hw wk reg tr ik wk
  have bu := ja_mem_l S P₀ dk jb ju.2
  have wb := sub w wd
  have xb := ja_mono_l S P₀ ((ju.1.mem dk).transitive i id') jv jb X xv
  have sb := rd_finite_seq_mem_l Z hw rb xb nw
    (fn0_function_l K ((fn0_of_function_l K par).mono_target_l (tb X xb)))
  have ub := gh_short_fill Z hw rb wb (tb w wb n nw) (tb X xb e ex) sb nw par fill
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ fn0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [w,X].get i,fun _ => w⟩
  obtain ⟨D,du,read⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal tr ju bu ψ ρ
    (Fin.cases wu (Fin.cases xu (fun i => i.elim0)))
  have val (f) : M.mem f D ↔ M.mem f B ∧ Fn0_d w X f := by
    rw [read]
    simp only [ψ,schema_eval,fn0_sat_l Z.1]
    rfl
  exact ⟨D,du,gh_short_stable Z tb rb wb xb val,
    (val u).mpr ⟨ub,fn0_of_function_l K (fill.function_l J par ex)⟩⟩

theorem gh_short_into {D : M.Domain} (ty : M.TransitiveSet Y)
    (dy : M.mem D Y) (cl : GhStableSpace Z w X D) (space : GhRelativeAssignments Z Y w X E) :
    M.MemberSubset D E :=
  fun u ud => (space.2 u (ty D dy u ud)).mpr (cl u ud).1

#print axioms gh_short_slice
#print axioms gh_short_into
end UltimateL.Intro.RankMarker
