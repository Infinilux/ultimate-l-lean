import UltimateL_InducedGeneric

/-!
# Lemma 2.15 for a rank window

For the uncollapsed model cut out by a rank V_θ above the tower, there
are no additional support or antichain rank assumptions. Nonemptiness
is derived from self-genericity, including in the absence of a specified
initial condition.
-/

namespace UltimateL.CollapseTrace

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CaptureModel
open UltimateL.GenericCriterion

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
  (e : Pe_d (M := M) (N := N) j) (z : M.Models ZFC) (n : N.Models KP)

include e in
theorem subset_iff (X Y : M.Domain) :
    M.MemberSubset X Y ↔ N.MemberSubset (j X) (j Y) := by
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => Y), fun _ => Y⟩
  exact (Formula.satisfies_subset_iff ρ .newest (.bound 1)).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_subset_iff (image_env_l j ρ) .newest (.bound 1)))

local notation "Z" => ZFC.models_zf_l z
local notation "m" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

include e in
theorem tower_rank_bounds {ω δ θ V B P R : M.Domain}
    (rank : V_d I δ V) (window : V_d I θ B) (above : M.mem V B)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P) :
    (∀ a, M.mem a P → ∀ x, towerSupport N (j a) x → members N (j B) x) ∧
    (∀ A, Maximal M P R P A → members N (j B) (j A)) := by
  have refines : Ft_refines_d I ω V P :=
    carrier.elim (fun f => f.refines_l I) (fun q => q.refines_l I)
  constructor
  · intro a ha x hx
    obtain ⟨av, X, _, u, _⟩ := refines.valid a ha
    have xv := ft_support_rank_l I Z rank av u
    have xb : M.MemberSubset X B := fun t h =>
      v_transitive_l I window V above t (v_transitive_l I rank X xv t h)
    exact (subset_iff e X B).mp xb x (((union_iff e X a).mp u x).mpr hx)
  · intro A ma
    have av : M.MemberSubset A V := fun a ha => (refines.valid a (ma.1.1 a ha).1).1
    exact (mem_iff e A B).mp (v_subset_mem_l I window above av)

include e n in
theorem generic_in_rank_window {ω δ θ V B P R : M.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω)) (limit : M.IsLimitOrdinal δ)
    (rank : V_d I δ V) (window : V_d I θ B) (above : M.mem V B)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (order : OrderGraph M P R)
    (sg : Capture.selfGeneric (towerSupport N) (towerMember N) (members N)
      (Maximal N (j P) (j R) (j P))
      (Capture.trace (ran (M := M) (N := N) j) (members N (j B)))) :
    Generic_d M P R P (Induced M N j P) := by
  have O : Cond_order_d M P R P :=
    carrier.elim (fun f => ft_order_l Z f order) (fun q => ct_order_l Z q order)
  obtain ⟨supportLow, antichainLow⟩ := tower_rank_bounds e z (R := R) rank window above carrier
  obtain ⟨A, ma, _⟩ := maximal_in_dense z O (E := P)
    (fun q hq hn => ⟨q, below_refl_l O hq hn, hq⟩)
  obtain ⟨p, _, hp⟩ := meets_maximal e m n.1 supportLow antichainLow sg A ma
  exact induced_generic e z n hw std limit rank carrier order supportLow antichainLow sg ⟨p, hp⟩

end UltimateL.CollapseTrace
