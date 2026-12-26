import UltimateL_WoodinGHSteelBoundedTwoStep
import UltimateL_WoodinGHSteelSmallRelabel
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRank
import YesMetaZFC.Model.Forcing.Truth.Isomorphism
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! Coverage of a fixed pair survives a genuinely new small test
forcing in a small ground extension. The input is old universal cover
up to a given infinite bound. The proof includes every fresh real
and preserves the literal checked tree parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 8500000 in
theorem gh_steel_cover_after_small
    {P U z b μ w Y F T S : M.Domain}
    (O : Cond_order_d M P U z)
    (std : ∃ s : Nat → M.Domain, Function.Surjective s)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ) (size : M.CardinalLessOrEqual I P μ)
    (old : ∀ D V, Cond_order_d M D V D → M.CardinalLessOrEqual I D μ →
      Cr_force_cover_d (M:=M) D V w Y F T S)
    {G} (g : Generic_d M P U z G) (gb : G b)
    (j : M.Domain → (extension_l M Z P U z G).Domain)
    (checks : ∀ a t, Check_d M b a t → Qval_d M P U z G t (j a)) :
    let E := extension_l M Z P U z G
    let ZE := preserves_zf_l O Z g
    ∀ (Q V : E.Domain), Cond_order_d E Q V Q →
      E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZE)) Q (j μ) →
      Cr_force_cover_d (M:=E) Q V (j w) (j Y) (j F) (j T) (j S) := by
  intro E ZE Q V OQ sm
  obtain ⟨s,onto⟩ := std
  obtain ⟨e,all⟩ := extension_countable_l Z (B:=P) (R:=U) (z:=z) (G:=G) s onto
  intro p qp np
  let row : Fin 5 → M.Domain := fun i => [w,Y,F,T,S].get i
  let checked : Fin 5 → E.Domain := j ∘ row
  obtain ⟨ν,cv⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l E ZE qp (checked i)).imp fun _ h => h.1)
  let ρ : Env E 5 := ⟨ν,fun _ => p⟩
  have names i := check_name_l E (check_range_l E ZE) qp (cv i)
  have checkedRow : checked = fun i => [j w,j Y,j F,j T,j S].get i := funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
  have cv' i : Check_d E p ([j w,j Y,j F,j T,j S].get i) (ν i) := by
    exact (congrFun checkedRow i) ▸ cv i
  refine ⟨ν,cv',forces_countable_l OQ ZE e all cr_tree_total_m cr_tree_total_m_freeClosed ρ names qp np ?_⟩
  intro H h hp σ vals
  let E₂ := extension_l E ZE Q V Q H
  let ZE₂ := preserves_zf_l OQ ZE h
  obtain ⟨f,ff⟩ := sm
  obtain ⟨Q',V',H',sub,OL,hl,_,relabel⟩ := gh_steel_relabel_small_l ZE OQ ff h
  obtain ⟨D,B,K,J,prod,bd,OD,gD,iso⟩ :=
    steel_two_step_extension_over_small_l Z O g gb j checks OL hl sub
  let Dext := extension_l M Z D B D J
  have de : M.CardinalLessOrEqual I D μ := by
    obtain ⟨i,hi⟩ := bd
    obtain ⟨l,li⟩ := ZF.infinite_product_l I Z hw inf size
      (ZF.exists_inclusionInjection Z I (fun _ h => h)) prod
    exact ZF.exists_compositionInjection Z I hi li
  obtain ⟨q,gq⟩ := gD.inhabited
  obtain ⟨k,kc,_,_⟩ := check_map_l OD Z gD gq
  obtain ⟨l,lc,_,_⟩ := check_map_l OQ ZE h hp
  have first x := (gval_check_map_l OD Z gD gq k kc x (k x)).mpr rfl
  have last x := (gval_check_map_l OQ ZE h hp l lc x (l x)).mpr rfl
  have iso' : Miso_over_d Dext E₂ (Gval_d M D B D J) (fun a => Gval_d E Q V Q H (j a)) :=
    iso.trans_l (relabel.symm_l.comp_l j)
  have sat := old D B OD de |>.truth_l C OD gD k first
  let σ₀ : Env Dext 5 := ⟨fun i => k (row i),fun _ => k w⟩
  let σ₁ : Env E₂ 5 := ⟨fun i => l (j (row i)),fun _ => l (j w)⟩
  have src : Formula.satisfies σ₀ cr_tree_total_m :=
    (cr_tree_total_sat_l (preserves_zf_l OD Z gD) σ₀).mpr (by
      have eq : σ₀.bound = fun i => [k w,k Y,k F,k T,k S].get i := funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
      rw [eq]; exact sat)
  have target : Formula.satisfies σ₁ cr_tree_total_m :=
    (iso'.formula_l k (l ∘ j) first (fun x => last (j x))
      (fun _ _ _ q₀ q₁ => q₀.unique_l OQ ZE h q₁) cr_tree_total_m row w).mp src
  have eq : σ.bound = σ₁.bound := funext fun i =>
    qval_unique_l (vals i) (lc _ _ (cv i))
  exact (Formula.closed_env_l _ cr_tree_total_m_freeClosed eq).mpr target

#print axioms gh_steel_cover_after_small

end UltimateL.Intro.RankMarker
