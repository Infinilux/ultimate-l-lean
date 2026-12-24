import UltimateL_WoodinGHWoodinAbsorptionChecked
import UltimateL_WoodinGHWoodinProjectionPreservation

/-! The external-countable form of Woodin 1.63 (4.1).
After the actual small factor has produced a witness of the original
projection, we construct a further collapse generic in the metatheory.
The witness survives that forcing by native wide-code absoluteness.
Same-size absorption and weak homogeneity then yield the universal
forcing statement in the original first-stage ground. The further
generic is not asserted to belong to the original ambient AD model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_woodin_absorb_projection_of_small_generic
    {Q T P U b w κ S c f g x : M.Domain}
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P)
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (size : M.CardinalLessOrEqual I Q κ)
    (space : Fseq_space_d I w κ P)
    (order : ∀ p q, Entry_d M p q U ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {H} (small : Generic_d M Q T Q H) (hb : H b)
    (j : M.Domain → (extension_l M Z Q T Q H).Domain)
    (inj : Function.Injective j)
    (full : ∀ a y, (extension_l M Z Q T Q H).mem y (j a) ↔ ∃ z, M.mem z a ∧ j z = y)
    (checks : ∀ x t, Check_d M b x t → Qval_d M Q T Q H t (j x))
    (truth : Formula.satisfies
      ⟨fun i => j ([w,S,c,f,g,x].get i),fun _ => j P⟩ ghWoodinProjectionFormula) :
    ∀ q, M.mem q P → q ≠ P →
      Check_forces_at_d P U P q ghWoodinProjectionFormula (fun i => [w,S,c,f,g,x].get i) := by
  let E := extension_l M Z Q T Q H
  let W := preserves_zf_l O Z small
  have LC := image_cond_order_l (ZF.modelsKP Z) W.1 j inj full L
  have ec : ∃ enumerate : Nat → E.Domain, Function.Surjective enumerate :=
    gh_woodin_countable_quotient Z count (P:=Q) (O:=T) (b:=Q) (G:=H)
  obtain ⟨a,empty,aw⟩ := hw.1.1
  have af : Fn0_d a κ a :=
    ⟨fun x hx => (empty x hx).elim,fun i ii => (empty i ii).elim,fun i ii => (empty i ii).elim⟩
  have ap := (space a).mpr ⟨a,aw,fn0_function_l (ZF.modelsKP Z) af⟩
  have an : a ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ ap)
  have ja : E.mem (j a) (j P) := (image_member_l j inj full).mpr ap
  have jn : j a ≠ j P := fun eq => an (inj eq)
  obtain ⟨G,gen,_⟩ := gh_woodin_generic_of_countable LC ec ja jn
  have hw' := image_omega_kp_l j inj full Z (ZF.modelsKP W) hw
  let v : Fin 6 → M.Domain := fun i => [w,S,c,f,g,x].get i
  obtain ⟨k,old,truth'⟩ := gh_woodin_projection_after_forcing W LC gen (j ∘ v) hw' truth
  exact gh_woodin_absorption_all_checked C O L hw card size space order top small hb j checks
    (fun _ _ _ _ => Iff.rfl) LC gen k old ghWoodinProjectionFormula gh_woodin_projection_formula_closed v truth'

#print axioms gh_woodin_absorb_projection_of_small_generic
end UltimateL.Intro.RankMarker
