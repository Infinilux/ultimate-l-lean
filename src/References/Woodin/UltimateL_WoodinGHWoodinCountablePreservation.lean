import UltimateL_WoodinGHCountableMeet
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters

/-! The countably-complete majority argument of Koellner–Woodin,
*Large Cardinals from Determinacy*, Lemma 6.16. A definable family of
subsets of an internally countable ordinal is almost everywhere equal
to a single ordinal-definable subset. The well-order of OD witnesses
and the degree cone measure are separate inputs to the application. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhWoodinMajority / ghWoodinMajority_m (D U α Q A) in M :=
  ⟪∀ ξ, ξ ∈ A ↔ ξ ∈ α ∧ ∃ S ∈ U, ∀ i, i ∈ S ↔ i ∈ D ∧ rd_entry0_sat_l(i,ξ,Q)⟫

set_option maxHeartbeats 1900000 in
theorem gh_woodin_majority_preservation {w D U α Q p L : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (ord : M.IsOrdinal α) (inj : M.IsSetInjectionFromTo J L α w)
    (dOD : Ob_d p D) (uOD : Ob_d p U) (qOD : Ob_d p Q) :
    ∃ A B, Hb_d p A ∧ M.MemberSubset A α ∧ M.mem B U ∧
      ∀ i, M.mem i B → ∀ ξ, M.mem ξ α → (Rd_entry_d i ξ Q ↔ M.mem ξ A) := by
  obtainₛ A,ar := ⟪ξ ∈ α | ∃ S ∈ U, ∀ i, i ∈ S ↔ i ∈ D ∧ rd_entry0_sat_l(i,ξ,Q)⟫ using J
  have law : GhWoodinMajority (M:=M) D U α Q A := ar
  let φ : UnarySchema 4 := ⟨closedₛ ghWoodinMajority_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [D,U,α,Q].get i,fun _ => p⟩
  have oa : Ob_d p A := by
    apply ob_closed_l Z p φ ρ (Fin.cases dOD (Fin.cases uOD
      (Fin.cases (ob_ordinal_l Z p ord) (Fin.cases qOD (fun i => i.elim0)))))
    intro B
    have eq : φ.denote ρ B ↔ GhWoodinMajority (M:=M) D U α Q B := by
      simp only [φ,schema_eval,ghWoodinMajority_sat_l Z.1]
      rfl
    exact eq.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun ξ => (h ξ).trans (law ξ).symm,
      fun e => e.symm ▸ law⟩
  have asub : M.MemberSubset A α := fun ξ ξa => ((ar ξ).mp ξa).1
  have ah : Hb_d p A := ha_of_members_l Z (oa_bracket_l.mpr oa) (fun ξ ξa =>
    ha_ordinal_l Z false p (ord.mem (asub ξ ξa)))
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ (point) F,ff,read := ⟪n ∈ w ↦ H ∈ U | ∀ i, i ∈ H ↔ i ∈ D ∧
    ∀ ξ ∈ α, rd_entry0_sat_l(ξ,n,L) → (rd_entry0_sat_l(i,ξ,Q) ↔ ξ ∈ A)⟫ using J
  case value =>
    intro n nw
    by_cases ex : ∃ ξ, M.mem ξ α ∧ Rd_entry_d ξ n L
    · obtain ⟨ξ,ξa,ξn⟩ := ex
      obtainₛ S,sr := ⟪i ∈ D | rd_entry0_sat_l(i,ξ,Q)⟫ using J
      have hsa : M.mem S U ↔ M.mem ξ A := by
        constructor
        · intro su
          exact (ar ξ).mpr ⟨ξa,S,su,sr⟩
        · intro xa
          obtain ⟨_,T,tu,tr⟩ := (ar ξ).mp xa
          exact (Z.1.eq_of_same_members T S (fun i => (tr i).trans (sr i).symm)) ▸ tu
      obtainₛ C,cr := ⟪i ∈ D | i ∉ S⟫
      have unique ξ' (xa : M.mem ξ' α) (xn : Rd_entry_d ξ' n L) : ξ' = ξ := inj.2 ξ' ξ n xn ξn
      by_cases xa : M.mem ξ A
      · have h i : M.mem i S ↔ M.mem i D ∧
          ∀ ξ', M.mem ξ' α → Rd_entry_d ξ' n L → (Rd_entry_d i ξ' Q ↔ M.mem ξ' A) := by
          refine (sr i).trans (and_congr_right fun _ => ⟨fun iq ξ' xα xn => ?_,fun b => (b ξ ξa ξn).mpr xa⟩)
          obtain rfl := unique ξ' xα xn
          exact iff_of_true iq xa
        exact ⟨S,hsa.mpr xa,h,fun T tr => Z.1.eq_of_same_members _ _ fun i => (h i).trans (tr i).symm⟩
      · have cu := (maximal_decides_d K pow ultra (fun i hi => ((sr i).mp hi).1) cr).resolve_left
          (fun su => xa (hsa.mp su))
        have h i : M.mem i C ↔ M.mem i D ∧
          ∀ ξ', M.mem ξ' α → Rd_entry_d ξ' n L → (Rd_entry_d i ξ' Q ↔ M.mem ξ' A) := by
          refine (cr i).trans (and_congr_right fun id => ⟨fun ni ξ' xα xn => ?_,fun b si => xa ((b ξ ξa ξn).mp ((sr i).mp si).2)⟩)
          obtain rfl := unique ξ' xα xn
          exact iff_of_false (fun q => ni ((sr i).mpr ⟨id,q⟩)) xa
        exact ⟨C,cu,h,fun T tr => Z.1.eq_of_same_members _ _ fun i => (h i).trans (tr i).symm⟩
    · have h i : M.mem i D ↔ M.mem i D ∧
          ∀ ξ, M.mem ξ α → Rd_entry_d ξ n L → (Rd_entry_d i ξ Q ↔ M.mem ξ A) :=
          ⟨fun id => ⟨id,fun ξ hξ hn => (ex ⟨ξ,hξ,hn⟩).elim⟩,And.left⟩
      exact ⟨D,ultra.1.2.1,h,fun T tr => Z.1.eq_of_same_members _ _ fun i => (h i).trans (tr i).symm⟩
  obtain ⟨B,bu,hit⟩ := gh_countable_meet Z ultra cc (fn0_of_function_l K ff)
  refine ⟨A,B,ah,asub,bu,fun i ib ξ ξa => ?_⟩
  obtain ⟨n,nw,ξn⟩ := inj.1.2.2 ξ ξa
  obtain ⟨H,_,nh⟩ := ff.2.2 n nw
  exact (((read n H).mp nh).2 i |>.mp (hit i ib n H nh)).2 ξ ξa ξn

#print axioms gh_woodin_majority_preservation
end UltimateL.Intro.RankMarker
