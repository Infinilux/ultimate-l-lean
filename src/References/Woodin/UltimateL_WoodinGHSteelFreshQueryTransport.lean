import UltimateL_WoodinGHSteelCase1SymmetricQuery
import YesMetaZFC.Model.Forcing.Truth.Isomorphism
import UltimateL_WoodinGHSteelJointRealUnion

/-! # Transport the literal Case 1 query through the fresh-ground comparison

The two real-set names must agree in the actual full isomorphism. Equality
of the full real sets of the two models, or generic homogeneity with only
their separate ground checks, would not identify this HC* query. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.WeakCollapse
universe u v

variable {M : Structure.{u}} {X : Structure.{u}} {Y : Structure.{v}}

/-- The parameter row is over the checked ground, with the literal
canonical symmetric-name values in its first slot. The two lifted
predicates and relative seed are constructed by the query itself. -/
theorem gh_steel_symmetric_checked_iso (f : X.Domain → Y.Domain)
    (mem : ∀ x y, X.mem x y ↔ Y.mem (f x) (f y))
    (inj : Function.Injective f) (onto : Function.Surjective f)
    (j : M.Domain → X.Domain) (k : M.Domain → Y.Domain) (checks : ∀ p, f (j p) = k p)
    {Rstar : X.Domain} {Sstar : Y.Domain} (rs : f Rstar = Sstar)
    {n : Nat} (χ : Formula 1 (n+11)) (params : Fin (n+10) → M.Domain) :
    Formula.satisfies (ghSteelCase1CheckedEnv Rstar j params) χ ↔
      Formula.satisfies (ghSteelCase1CheckedEnv Sstar k params) χ := by
  let ρ := ghSteelCase1CheckedEnv Rstar j params
  let σ := ghSteelCase1CheckedEnv Sstar k params
  have align i : f (ρ.bound i) = σ.bound i := Fin.cases rs (fun i => checks (params i)) i
  let k₀ := (fun i : Fin (n+11) => ρ.bound i)
  let k₁ := (fun i : Fin (n+11) => σ.bound i)
  have iso : Miso_over_d X Y (fun i x => k₀ i = x) (fun i y => k₁ i = y) := by
    refine ⟨f,mem,inj,onto,fun i x => ?_⟩
    exact ⟨fun eq => (align i).symm.trans (congrArg f eq),fun eq => inj ((align i).trans eq)⟩
  exact iso.formula_l k₀ k₁ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.symm.trans h2) χ id 0

theorem gh_steel_case1_transport_checked_row (f : X.Domain → Y.Domain)
    (mem : ∀ x y, X.mem x y ↔ Y.mem (f x) (f y))
    (inj : Function.Injective f) (onto : Function.Surjective f)
    (j : M.Domain → X.Domain) (k : M.Domain → Y.Domain) (checks : ∀ p, f (j p) = k p)
    {Rstar : X.Domain} {Sstar : Y.Domain} (rs : f Rstar = Sstar)
    {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2)) (params : Fin (n+10) → M.Domain) :
    Formula.satisfies (ghSteelCase1CheckedEnv Rstar j params) (ghSteelCase1SymmetricQuery_m φ ψ) ↔
      Formula.satisfies (ghSteelCase1CheckedEnv Sstar k params) (ghSteelCase1SymmetricQuery_m φ ψ) :=
  gh_steel_symmetric_checked_iso f mem inj onto j k checks rs (ghSteelCase1SymmetricQuery_m φ ψ) params

set_option maxHeartbeats 4500000 in
/-- The matrix can also read actually transported real points rather
than names checked in the smaller ground. This is useful when a
query point first appears in the small continuation. -/
theorem gh_steel_case1_transport_literal_env (f : X.Domain → Y.Domain)
    (mem : ∀ x y, X.mem x y ↔ Y.mem (f x) (f y))
    (inj : Function.Injective f) (onto : Function.Surjective f)
    {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2)) (closed : ψ.FreeClosed)
    (ρ : Env X (n+11)) (σ : Env Y (n+11)) (align : ∀ i, f (ρ.bound i) = σ.bound i) :
    Formula.satisfies ρ (ghSteelCase1SymmetricQuery_m φ ψ) ↔
      Formula.satisfies σ (ghSteelCase1SymmetricQuery_m φ ψ) := by
  let k₀ := (fun i : Fin (n+11) => ρ.bound i)
  let k₁ := (fun i : Fin (n+11) => σ.bound i)
  have iso : Miso_over_d X Y (fun i x => k₀ i = x) (fun i y => k₁ i = y) := by
    refine ⟨f,mem,inj,onto,fun i x => ?_⟩
    exact ⟨fun eq => (align i).symm.trans (congrArg f eq),fun eq => inj ((align i).trans eq)⟩
  let q := ghSteelCase1SymmetricQuery_m φ ψ
  have changeFree : q.FreeClosed := gh_steel_case1_symmetric_query_closed φ ψ closed
  let ρ' : Env X (n+11) := ⟨ρ.bound,fun _ => ρ.bound 0⟩
  let σ' : Env Y (n+11) := ⟨σ.bound,fun _ => σ.bound 0⟩
  exact (Formula.closed_env_l q changeFree (ρ := ρ) (η := ρ') rfl).trans
    ((iso.formula_l k₀ k₁ (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h1.symm.trans h2) q id 0).trans
        (Formula.closed_env_l q changeFree (ρ := σ') (η := σ) rfl))

set_option maxHeartbeats 8500000 in
/-- The same closed symmetric-real assertion has the same truth in
every given old product extension and every fresh product extension
after the actual small forcing. The ordinary reals may differ; the
canonical bounded-prefix real union and literal checked row agree
in the absorption isomorphism. -/
theorem gh_steel_symmetric_checked_after_small {n : Nat} (C : M.Models ZFC)
    {w A P R W Q T b κ o one r : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (heights : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A w W)
    (row : Entry_d M o κ A)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w κ)
    (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q κ)
    (O : Cond_order_d M Q T Q) (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (product : Fp_product_d (ZFC.models_zf_l C) w A P R)
    (name : Rp_name_d (ZFC.models_zf_l C) w A P r)
    {g} (hg : Generic_d M Q T Q g) (gb : g b) :
    let Z := ZFC.models_zf_l C
    let E := extension_l M Z Q T Q g
    let ZE := preserves_zf_l O Z hg
    ∀ (j : M.Domain → E.Domain) (_ji : Function.Injective j)
      (_jf : ∀ a y, E.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
      (_checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q g t (j a))
      {K} (_k : Generic_d E (j P) (j R) (j P) K),
    let Y := extension_l E ZE (j P) (j R) (j P) K
    ∀ (kY : E.Domain → Y.Domain) (_checkedY : ∀ p, Gval_d E (j P) (j R) (j P) K p (kY p))
      {rY : E.Domain} (_nameY : Rp_name_d ZE (j w) (j A) (j P) rY)
      {Y₀ : Y.Domain} (_valY : Qval_d E (j P) (j R) (j P) K rY Y₀)
      {G₀} (_g₀ : Generic_d M P R P G₀),
    let X₀ := extension_l M Z P R P G₀
    ∀ (j₀ : M.Domain → X₀.Domain) (_checked₀ : ∀ p, Gval_d M P R P G₀ p (j₀ p))
      {Xstar : X₀.Domain} (_valX : Qval_d M P R P G₀ r Xstar)
      (χ : Formula 1 (n+11)) (_cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain),
      Formula.satisfies (ghSteelCase1CheckedEnv Xstar j₀ params) χ ↔
        Formula.satisfies (ghSteelCase1CheckedEnv Y₀ (kY ∘ j) params) χ := by
  intro Z E ZE j ji jf checks K k Y kY checkedY rY nameY Y₀ valY G₀ g₀ X₀ j₀ checked₀ Xstar valX χ cl params
  let OP := product.order_l Z
  obtain_dep ⟨J,U,joint,OJ⟩ := product_order_l Z O OP
  obtain_dep ⟨G,whole,f,mem,inj,onto,over,r',Fstar,Ffresh,nfresh,vOld,vFresh,fresh⟩ :=
    gh_fresh_absorbed_symmetric_reals C hw ho empty hone suc heights row card size O hb top
      product name joint OJ hg gb j ji jf checks k
  have eqName := nfresh.unique_l ZE nameY
  have eqVal : Ffresh = Y₀ := qval_unique_l (eqName ▸ vFresh) valY
  obtain_dep ⟨p,hp⟩ := whole.inhabited
  obtain_dep ⟨j',check',_,_⟩ := check_map_l OP Z whole hp
  have chk a := (gval_check_map_l OP Z whole hp j' check' a (j' a)).mpr rfl
  have fixed a : f (j' a) = kY (j a) := ((over a (j' a)).mp (chk a)).unique_l
    ((product.ground_image_l Z ZE j ji jf hw
      (image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw) heights).order_l ZE) ZE k (checkedY (j a))
  have oldTruth := gh_steel_symmetric_checked_formula_same Z hw heights product name empty χ cl params
    g₀ whole j₀ j' checked₀ chk valX vOld
  have moved := gh_steel_symmetric_checked_iso f mem inj onto j' (kY ∘ j) fixed
    (fresh.trans eqVal) χ params
  exact oldTruth.trans moved

#print axioms gh_steel_symmetric_checked_after_small
#print axioms gh_steel_case1_transport_checked_row
#print axioms gh_steel_case1_transport_literal_env
end UltimateL.Intro.RankMarker
