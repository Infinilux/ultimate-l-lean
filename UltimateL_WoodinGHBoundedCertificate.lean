import UltimateL_WoodinGHReadyCountableUnion

import UltimateL_WoodinGHBoundedCuts

/-! A small positive interpolant cannot recover an omitted object,
even indirectly via an oracle coding a legal global certificate.
All tests are actual finite formulas over the reals of the model.
No regularity of the interpolation domain is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R A S U Q H D : M.Domain}

include Z in
set_option maxHeartbeats 1400000 in
theorem gh_ready_rt_read {k : Nat}
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (hu : M.mem H U)
    (φ : Rt_form_m (k+1)) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (read : ∀ z, M.mem z D ↔ M.mem z R ∧ Rt_truth_d H R φ (Fin.cases z v)) :
    M.mem D U := by
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr su ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru := tr S su R rs
  let t : Fin (k+1) → Term (k+3) := Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let ψ : Delta0UnarySchema (k+2) := {
    code := closedₛ[rt_lower_closed_l φ (.bound ⟨1,by omega⟩) (.bound ⟨2,by omega⟩)
      t rfl rfl (Fin.cases rfl (fun _ => rfl))]
      rt_lower_m φ (.bound ⟨1,by omega⟩) (.bound ⟨2,by omega⟩) t
    delta0 := deltaₛ rt_lower_delta_l .. }
  let ρ : Env M (k+2) := ⟨Fin.cases H (Fin.cases R v),fun _ => R⟩
  have params : ∀ i, M.mem (ρ.bound i) U :=
    Fin.cases hu (Fin.cases ru (fun i => tr R ru (v i) (vr i)))
  obtain ⟨B,bu,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev ru ψ ρ params
  suffices B = D by exact this ▸ bu
  apply Z.1.eq_of_same_members
  intro z
  refine (law z).trans (Iff.trans ?_ (read z).symm)
  refine and_congr_right fun _ => ?_
  simp only [ψ,schema_read,rt_lower_sat_l Z.1]
  have a : (fun i => (t i).eval (ρ.push z)) = Fin.cases z v :=
    funext (Fin.cases rfl (fun _ => rfl))
  exact Iff.of_eq (congrArg (Rt_truth_d H R φ) a)


include Z in
/-- The oracle need not be the only legal one. Any instance of a
real-parameter formula reading D from H already suffices. -/
theorem gh_omitted_rt_oracle {k : Nat}
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (miss : ¬ M.mem D U)
    (φ : Rt_form_m (k+1)) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (read : ∀ z, M.mem z D ↔ M.mem z R ∧ Rt_truth_d H R φ (Fin.cases z v)) :
    ¬ M.mem H U :=
  fun hu => miss (gh_ready_rt_read Z seed tr su ready hu φ v vr read)

/-- The *projection* of a local interpolation tree cannot be
a projective oracle for a global certificate reading an omitted D.
No assumption on the size of the tree, or on the cut, is needed. -/
theorem gh_omitted_rt_no_tree_recovery {k l : Nat}
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (miss : ¬ M.mem D U)
    (capture : ∀ B, M.MemberSubset B R → GhPositiveTree Z w B → M.mem B U)
    (φ : Rt_form_m (k+1)) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (read : ∀ z, M.mem z D ↔ M.mem z R ∧ Rt_truth_d H R φ (Fin.cases z v))
    (ψ : Rt_form_m (l+1)) (u : Fin l → M.Domain) (ur : ∀ i, M.mem (u i) R)
    (recover : ∀ z, M.mem z H ↔ M.mem z R ∧ Rt_truth_d Q R ψ (Fin.cases z u))
    (sub : M.MemberSubset Q R) : ¬ GhPositiveTree Z w Q :=
  fun tree => gh_omitted_rt_oracle Z seed tr su ready miss φ v vr read
    (gh_ready_rt_read Z seed tr su ready (capture Q sub tree) ψ u ur recover)

#print axioms gh_ready_rt_read
#print axioms gh_omitted_rt_oracle
#print axioms gh_omitted_rt_no_tree_recovery
end UltimateL.Intro.RankMarker

