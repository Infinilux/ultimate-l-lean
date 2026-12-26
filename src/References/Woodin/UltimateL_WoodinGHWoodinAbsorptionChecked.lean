import UltimateL_WoodinGHWoodinHomogeneousChecked
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Truth.Isomorphism

/-! The same-size collapse absorption needed in Woodin 1.63 (4.1).
Start with the *given* small generic and a subsequent collapse generic;
the native product absorption identifies that actual two-step extension
with one collapse extension over the original ground. Weak homogeneity
then promotes the original checked truth to all positive conditions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_woodin_absorption_all_checked
    {Q T P U b w κ : M.Domain}
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P)
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (size : M.CardinalLessOrEqual I Q κ)
    (space : Fseq_space_d I w κ P)
    (order : ∀ p q, Entry_d M p q U ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {H} (small : Generic_d M Q T Q H) (hb : H b)
    (j : M.Domain → (extension_l M Z Q T Q H).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M Q T Q H t (j x))
    {J}
    (same : ∀ x y, (extension_l M Z Q T Q H).mem x (j P) →
      (extension_l M Z Q T Q H).mem y (j P) →
      (Entry_d (extension_l M Z Q T Q H) x y (j U) ↔
        Entry_d (extension_l M Z Q T Q H) x y J))
    (K : Cond_order_d (extension_l M Z Q T Q H) (j P) J (j P))
    {G} (gen : Generic_d (extension_l M Z Q T Q H) (j P) J (j P) G)
    (k : (extension_l M Z Q T Q H).Domain →
      (extension_l (extension_l M Z Q T Q H) (preserves_zf_l O Z small) (j P) J (j P) G).Domain)
    (old : ∀ a, Gval_d (extension_l M Z Q T Q H) (j P) J (j P) G a (k a))
    {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    (truth : Formula.satisfies ⟨fun i => k (j (v i)),fun _ => k (j P)⟩ φ) :
    ∀ q, M.mem q P → q ≠ P → Check_forces_at_d P U P q φ v := by
  let E := extension_l M Z Q T Q H
  let W := preserves_zf_l O Z small
  obtain ⟨F,gF,iso⟩ := fseq_pair_absorption_l C O L hw card size space order
    top small hb j checks same K gen
  obtain ⟨q,qF⟩ := gF.inhabited
  obtain ⟨l,cl,_,_⟩ := check_map_l L Z gF qF
  have gl a : Gval_d M P U P F a (l a) :=
    (gval_check_map_l L Z gF qF l cl a (l a)).mpr rfl
  have read := iso.formula_l l (k ∘ j) gl (fun a => old (j a))
    (fun _ _ _ x y => x.unique_l K W gen y) φ v P
  exact gh_woodin_collapse_generic_all_checked Z hw space order L φ fc v
    gF l gl (read.mpr truth)

#print axioms gh_woodin_absorption_all_checked
end UltimateL.Intro.RankMarker
