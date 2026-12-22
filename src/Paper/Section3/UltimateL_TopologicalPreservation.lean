import UltimateL_TreeComplement

/-!
# Poveda Lemma 3.3 with the topological definition

The hypothesis that the forcing adds no reals is itself expressed by
forcing that the old real space is still the full Baire space. This is
not restricted to countably closed forcings. All conditions and names
are internal to the arbitrary ground model; no external well-foundedness
or countability of the model is assumed.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SameReals / sameReals_m (a:2) bound in M using I, Z.1
    satisfies sameReals_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1])⟫

attribute [local simp] sameReals_m_freeClosed in
set_predicate NoNewReals / noNewReals_m (P U z w R) in M using
    sameReals_m, sameReals_m_freeClosed, Z.1, Z satisfies noNewReals_sat_l :=
  ⟪∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:2,
    check_sat_l(p,w,τ[0]) ∧ check_sat_l(p,R,τ[1]) ∧
    force_at_anchor_sat_l(τ,P,U,z,p,p))⟫

set_predicate Preserved / preserved_m (a:3) bound in M
    satisfies preserved_sat_l :=
  ⟪∃ Δ, TopGamma(a[0] ,a[1] ,Δ) ∧ a[2] ⊆ Δ⟫

set_predicate OldCollection / oldCollection_m (a:10) bound in M using Z, I, Z.1
    satisfies oldCollection_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) ∧ TopGamma(a[0] ,a[1] ,a[2]) ∧
    noNewReals_sat_l(a[7] ,a[8] ,a[9] ,a[0] ,a[1]) ∧
    check_sat_l(a[3] ,a[0] ,a[4]) ∧ check_sat_l(a[3] ,a[1] ,a[5]) ∧
    check_sat_l(a[3] ,a[2] ,a[6])⟫

attribute [local simp] preserved_m_freeClosed in
set_predicate ForcesPreservation / forcesPreservation_m (P U z w R Γ) in M using
    preserved_m, preserved_m_freeClosed, Z.1, Z satisfies forcesPreservation_sat_l :=
  ⟪∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:3,
    check_sat_l(p,w,τ[0]) ∧ check_sat_l(p,R,τ[1]) ∧ check_sat_l(p,Γ,τ[2]) ∧
    force_at_anchor_sat_l(τ,P,U,z,p,p))⟫
attribute [local simp] sameReals_m_freeClosed in
set_predicate NoNewRealsAt / noNewRealsAt_m (P U z p w R) in M using
    sameReals_m, sameReals_m_freeClosed, Z.1, Z satisfies noNewRealsAt_sat_l :=
  ⟪∃ τ:2, check_sat_l(p,w,τ[0]) ∧ check_sat_l(p,R,τ[1]) ∧
    force_at_anchor_sat_l(τ,P,U,z,p,p)⟫

set_predicate OldCollectionAt / oldCollectionAt_m (a:10) bound in M using Z, I, Z.1
    satisfies oldCollectionAt_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) ∧ TopGamma(a[0] ,a[1] ,a[2]) ∧
    noNewRealsAt_sat_l(a[7] ,a[8] ,a[9] ,a[3] ,a[0] ,a[1]) ∧
    check_sat_l(a[3] ,a[0] ,a[4]) ∧ check_sat_l(a[3] ,a[1] ,a[5]) ∧
    check_sat_l(a[3] ,a[2] ,a[6])⟫

end Syntax

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U z w R Γ : M.Domain} (ord : Cond_order_d M P U z)
    {G : M.Domain → Prop} (g : Generic_d M P U z G)
local_alias "E" => extension_l M Z P U z G
local_alias "ZE" => preserves_zf_l ord Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- Generic-extension form of Lemma 3.3, with actual topological Γ∞
both in the ground and in the extension. -/
theorem lemma33_topological (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (j : M.Domain → E.Domain) (gr : ∀ x, Gval_d M P U z G x (j x))
    (same : Baire_d J (j w) (j R)) {Δ : E.Domain}
    (new : TopGamma (M := E) (j w) (j R) Δ) : E.MemberSubset (j Γ) Δ :=
  lemma33 C ord g real ((topGamma_iff_gamma Z real (theorem32 C)).mp good)
    j gr same ((topGamma_iff_gamma ZE same (theorem32 (preserves_zfc_l ord C g))).mp new)

theorem NoNewRealsAt.truth {p} (h : NoNewRealsAt (M := M) P U z p w R)
    (gp : G p) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M p a t → Qval_d M P U z G t (j a)) :
    Baire_d J (j w) (j R) := by
  obtain_dep ⟨τ,c₀,c₁,f⟩ := h
  let ρ : Env M 2 := ⟨τ,fun _ => p⟩
  let η : Env E 2 := ⟨fun i => [j w,j R].get i,fun _ => j p⟩
  have values : ∀ i, Qval_d M P U z G (ρ.bound i) (η.bound i) :=
    Fin.cases (ck _ _ c₀) (Fin.cases (ck _ _ c₁) (fun i => i.elim0))
  exact (sameReals_sat_l ZE η).mp ((forcing_closed_truth_l Z ord g _
    sameReals_m_freeClosed ρ η values).mp ⟨p,gp,f⟩)

theorem NoNewReals.truth (h : NoNewReals (M := M) P U z w R)
    {p} (gp : G p) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M p a t → Qval_d M P U z G t (j a)) :
    Baire_d J (j w) (j R) :=
  NoNewRealsAt.truth C ord g (h p (g.proper p gp).1 (g.proper p gp).2) gp j ck

include ord in
/-- Localized Lemma 3.3: the named old Baire space only has to remain
complete below `p`. The forcing need not preserve reals below other conditions. -/
theorem lemma33_forced_at (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    {p t₀ t₁ t₂ : M.Domain} (hp : M.mem p P) (ne : p ≠ z)
    (adds : NoNewRealsAt (M := M) P U z p w R)
    (c₀ : Check_d M p w t₀) (c₁ : Check_d M p R t₁) (c₂ : Check_d M p Γ t₂) :
    Forces_d M P U z preserved_m ⟨fun i => [t₀,t₁,t₂].get i, fun _ => p⟩ p := by
  let ρ : Env M 10 := ⟨fun i => [w,R,Γ,p,t₀,t₁,t₂,P,U,z].get i,fun _ => p⟩
  have data : Formula.satisfies ρ oldCollectionAt_m :=
    (oldCollectionAt_sat_l Z ρ).mpr ⟨real,good,adds,c₀,c₁,c₂⟩
  let e : Fin 3 → Term 10 := fun i => .bound ([4,5,6].get i)
  have names : ∀ i, Name_d M P ((e i).eval ρ) :=
    Fin.cases (check_name_l M (check_range_l M Z) hp c₀)
      (Fin.cases (check_name_l M (check_range_l M Z) hp c₁)
        (Fin.cases (check_name_l M (check_range_l M Z) hp c₂) (fun i => i.elim0)))
  have f := forces_of_countable_generics_l (Γ := ZFC)
    preserved_m preserved_m_freeClosed oldCollectionAt_m oldCollectionAt_m_freeClosed e
    (.bound 7) (.bound 8) (.bound 9) (.bound 3)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN _ η o _ _ _ input _ h gh ξ values => by
      obtain ⟨hr,hg,adds',cw,cr,cg⟩ := (oldCollectionAt_sat_l ZN η).mp input
      obtain ⟨j,ck,_,_⟩ := check_map_l o ZN h gh
      have gr x := (gval_check_map_l o ZN h gh j ck x (j x)).mpr rfl
      have same := NoNewRealsAt.truth CN o h adds' gh j ck
      obtain ⟨Δ,hΔ⟩ := topGamma_exists (preserves_zf_l o ZN h) (j (η.bound 0)) (j (η.bound 1))
      have sub := lemma33_topological CN o h hr hg j gr same hΔ
      have eq₀ := qval_unique_l (values 0) (ck _ _ cw)
      have eq₁ := qval_unique_l (values 1) (ck _ _ cr)
      have eq₂ := qval_unique_l (values 2) (ck _ _ cg)
      apply (preserved_sat_l (preserves_zf_l o ZN h).1 ξ).mpr
      change Preserved (M := _) ξ.bound
      have eq : ξ.bound = (fun i => [j (η.bound 0),j (η.bound 1),j (η.bound 2)].get i) :=
        funext (Fin.cases eq₀ (Fin.cases eq₁ (Fin.cases eq₂ (fun k => k.elim0))))
      rw [eq]
      exact ⟨Δ,hΔ,sub⟩)
    Z C ρ ord names hp ne data
  have same : (fun i => (e i).eval ρ) = (fun i : Fin 3 => [t₀,t₁,t₂].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
  exact (forces_env_l Z.1 _ preserved_m_freeClosed _ _ (congrFun same) _).mp f

include ord in
/-- Lemma 3.3, directly at the level of the forcing predicate. -/
theorem lemma33_forced (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (adds : NoNewReals (M := M) P U z w R) :
    ForcesPreservation (M := M) P U z w R Γ := by
  intro p hp ne
  obtain ⟨t₀,c₀,_,_⟩ := zf_check_l M Z hp w
  obtain ⟨t₁,c₁,_,_⟩ := zf_check_l M Z hp R
  obtain ⟨t₂,c₂,_,_⟩ := zf_check_l M Z hp Γ
  have f := lemma33_forced_at C ord real good hp ne (adds p hp ne) c₀ c₁ c₂
  exact_pack ⟨fun i => [t₀,t₁,t₂].get i,c₀,c₁,c₂,f⟩

end UltimateL.Sealing
