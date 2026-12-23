import UltimateL_WoodinGHPackRows

/-! Uniformly collect all assignments from the larger carrier at one
lower Jensen level, provided their membership codes lie in the rank. -/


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

variable {D L P W V β f g y u l m d : M.Domain}

theorem gh_pack_unpack (tx : M.TransitiveSet X)
    (lim : M.IsLimitOrdinal b) (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b L)
    (wl : M.mem w L) (xl : M.mem X L) (pl : M.mem P L)
    (prod : M.IsCartesianProduct J P w X)
    (ff : M.IsSetFunctionFromTo J f w X)
    (code : ∀ p, M.mem p H ↔ GhPackEntry (M:=M) w X f p) (hl : M.mem H L) : M.mem f L := by
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghPackRead_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_pack_read_delta .. }
  let ρ : Env M 3 := ⟨fun i => [w,X,H].get i,fun _ => w⟩
  obtain ⟨G,gl,read⟩ := plain_jensen_limit_separation Z lim tr lev pl ψ ρ
    (Fin.cases wl (Fin.cases xl (Fin.cases hl (fun i => i.elim0))))
  have eq : G = f := by
    apply Z.1.eq_of_same_members
    intro p
    have val : M.mem p G ↔ M.mem p P ∧ GhPackRead (M:=M) w X H p := by
      rw [read]
      simp only [ψ,schema_eval,ghPackRead_sat_l Z.1]
      rfl
    rw [val,gh_pack_read Z ff code tx p]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,iw,v,vx,pair,_⟩ := h
    exact (prod p).mpr ⟨i,iw,v,vx,pair⟩
  exact eq ▸ gl

theorem gh_pack_bounded_space (ty : M.TransitiveSet Y) (ly : M.mem L Y)
    (lim : M.IsLimitOrdinal κ) (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S κ U)
    (wu : M.mem w U) (xu : M.mem X U) (lu : M.mem L U)
    (space : GhRelativeAssignments Z Y w X E) (all : M.MemberSubset E L) : M.mem E U := by
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ fn0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [w,X].get i,fun _ => w⟩
  obtain ⟨G,gu,cut⟩ := plain_jensen_limit_separation Z lim tr lev lu ψ ρ
    (Fin.cases wu (Fin.cases xu (fun i => i.elim0)))
  have eq : G = E := by
    apply Z.1.eq_of_same_members
    intro f
    have val : M.mem f G ↔ M.mem f L ∧ Fn0_d w X f := by
      rw [cut]
      simp only [ψ,schema_eval,fn0_sat_l Z.1]
      rfl
    rw [val]
    refine ⟨fun h => (space.2 f (ty L ly f h.1)).mpr (fn0_function_l K h.2),fun fe => ?_⟩
    exact ⟨all f fe,fn0_of_function_l K ((space.2 f (ty E space.1 f fe)).mp fe)⟩
  exact eq ▸ gu

#print axioms gh_pack_unpack
#print axioms gh_pack_bounded_space
end UltimateL.Intro.RankMarker
