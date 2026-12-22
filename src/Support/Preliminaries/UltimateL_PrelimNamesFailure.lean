import UltimateL_PrelimAligned
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} (c : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l c
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
variable {ω μ α β γ τ W V B R z b : M.Domain} {G : M.Domain → Prop}

variable (O : Cond_order_d M B R z) (g : Generic_d M B R z G)
local notation "E" => extension_l M (ZFC.models_zf_l c) B R z G
local notation "ZE" => preserves_zf_l O (ZFC.models_zf_l c) g
local notation "IZ" => kp_pair_l (ZF.modelsKP (preserves_zf_l O (ZFC.models_zf_l c) g))
variable {N : Structure.{v}} {D : Structure.{w}}
    (d : N.Models ZFC) (wz : D.Models ZF)
    {κ σ : M.Domain}

include wz in
/-- Direct application of the common rank equality at the larger
ordinal κ, taking the counterexample and parameter as *ground names*.
The evaluation at arbitrary y need only be ruled out for names below μ. -/
theorem names_failure (hw : M.IsOmega ω) (above : M.mem ω μ)
    (lim : M.IsLimitOrdinal μ) (rank : V_d I μ V)
    (small : RankSmall I μ) (low : M.mem B V)
    (lt : M.mem μ κ) (high : M.IsLimitOrdinal κ)
    (i : (E).Domain → D.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, D.mem y (i a) ↔ ∃ x, (E).mem x a ∧ i x = y)
    (j : N.Domain → D.Domain) (ji : Function.Injective j)
    (fj : ∀ a y, D.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {t : D.Domain} (fix : ∀ y, Gval_d M B R z G κ y → i y = t)
    (aligned : ∃ a U : (E).Domain, ∃ a' U' : N.Domain,
      i a = t ∧ j a' = t ∧ V_d IZ a U ∧ V_d (kp_pair_l (ZF.modelsKP
        (ZFC.models_zf_l d))) a' U' ∧ i U = j U')
    (φ : Delta0BinarySchema 1) (tv : M.mem τ V) (sv : M.mem σ V)
    {a x : (E).Domain} (ta : Qval_d M B R z G τ a) (sx : Qval_d M B R z G σ x)
    (bad : ∀ ν, M.mem ν V → ∀ y, Qval_d M B R z G ν y → ¬ Formula.satisfies
      (((⟨fun _ => a,fun _ => a⟩ : Env E 1).push x).push y) φ.code.erase) :
    ∃ b u : N.Domain, j b = i a ∧ j u = i x ∧ ∀ y, ¬ Formula.satisfies
      (((⟨fun _ => b,fun _ => b⟩ : Env N 1).push u).push y) φ.code.erase := by
  obtain ⟨q,hq⟩ := g.inhabited
  obtain ⟨e,ec,ef,ei⟩ := check_map_l O Z g hq
  obtain ⟨hw',above',card',small'⟩ := preserved_cut c O g hq hw above lim rank small low e ei ef ec
  obtain ⟨α,U,α',U',eq,eq',r,r',align⟩ := aligned
  have hκ := fix (e κ) ((gval_check_map_l O Z g hq e ec _ _).mpr rfl)
  have ida : α = e κ := ii (eq.trans hκ.symm)
  subst α
  obtain ⟨T,rt⟩ := ZF.v_exists_l IZ ZE card'.1
  have card := CutSmall.cardinal c rank lim (small.cut c lim rank)
  have cover := cardinal_name_cover Z hw above card rank low O g hq e ei ef ec rt
  have high' := (KP.kp_limit_image_l (ZF.modelsKP Z) (ZF.modelsKP ZE) e ei ef).mp high
  refine aligned_failure (preserves_zfc_l O c g) d wz i ii fi j ji fj r r'
    high' (eq.trans eq'.symm) align ((KP.kp_mem_image_l e ei ef).mpr lt)
    rt hw' above' card' small' φ ((cover a).mpr ⟨τ,tv,ta⟩)
    ((cover x).mpr ⟨σ,sv,sx⟩) ?_
  intro y hy
  obtain ⟨ν,hν,val⟩ := (cover y).mp hy
  exact bad ν hν y val

end UltimateL.Prelim
