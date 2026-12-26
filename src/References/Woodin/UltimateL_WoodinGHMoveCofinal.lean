import UltimateL_WoodinGHMoveFork
import UltimateL_WoodinGHMoveDerivation
import UltimateL_WoodinGHReadyUniformRoots

/-! Apply the rank disagreement to the actual real of an indexed
gap at cofinally many simultaneous Jensen decoding levels. The level
is chosen before the ordinal, the additional test and its lower bound. -/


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
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}


variable {I : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g)

include gap in
set_option maxHeartbeats 2100000 in
theorem gh_move_cofinal (lt : M.mem l θ) :
    ∃ A S β T, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y) ∧
      M.mem l β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem w T ∧ M.mem R T ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      (∀ y, M.mem y R → (GhNativeRootDecoder (M:=M) T y decode ↔ Od_d y)) ∧
      (∃ q, GhFixedHit (M:=M) T q x) ∧
      ∀ q, GhFixedHit (M:=M) T q x → ∀ ψ : Formula 1 2, ψ.FreeClosed →
        GhMovePoint (M:=M) ψ T q x → ∀ δ, M.IsOrdinal δ → M.CardinalLessOrEqual J δ w →
          M.MemberSubset δ q → GhMoveFork Z ψ T w R q x δ := by
  obtain ⟨A,S,ar,seed,all⟩ := gap.generator
  obtain ⟨β,T,_,lb,bt,lim,lev,tt,_,_,⟨st,ready⟩,read⟩ :=
    gh_ready_uniform_roots_cofinal Z gap.real gap.theta ar seed all lt
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have rt := plain_jensen_limit_rud Z lim lev
  have rT := tt S st R rs
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z gap.real rt rT
  exact ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rt,wt,rT,⟨st,ready⟩,read,
    (gh_fixed_hit_exists Z tt rt gap.real.1 wt).mp ((read x gap.xr).mpr gap.od),
    fun _ fixed ψ closed test _ od sd dq => gh_move_fork Z ψ closed gap tt rt wt fixed test od sd dq⟩

#print axioms gh_move_cofinal
end UltimateL.Intro.RankMarker
