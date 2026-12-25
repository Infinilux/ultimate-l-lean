import UltimateL_WoodinIssue30ShellComparison
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.Stationary.CaptureStationary
/-!
# Steel 6.7: a single advance with protection at every earlier height

The set of heights A is not required to be an omega-sequence or to
be countable. Its only spacing requirement is that A ∩ δ is bounded
below every δ in A. This is why successor Woodins are used.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}

set_predicate Catches / catches_m (w X δ) in M using I, Z.1 :=
  ⟪∀ V, v_sat_l(δ,V) → ∀ D ∈ X, D ⊆ V → Ct_predense_d(w,V,D) → Ch_capture_d(D,X)⟫

set_predicate Safe / safe_m (A U δ R) in M using I, Z.1 :=
  ⟪U ⊆ R ∧ (∃ V, v_sat_l(δ,V) ∧ R ∈ V) ∧
    ∀ ε ∈ A, ε ∈ δ → ∀ W, v_sat_l(ε,W) → ∀ D, D ⊆ W → D ∈ R⟫

structure Heights (w A U Λ : M.Domain) : Prop where
  ord : M.IsOrdinal Λ
  sub : M.MemberSubset A Λ
  wood : ∀ δ, M.mem δ A → Woodin_d I δ
  support : ∀ δ V, M.mem δ A → V_d I δ V → M.mem U V
  gap : ∀ δ, M.mem δ A → ∃ γ, M.mem γ δ ∧ ∀ ε, M.mem ε A → M.mem ε δ → M.mem ε γ

namespace Heights
variable {C}
theorem safe (a : Heights C w A U Λ) (hδ : M.mem δ A) :
    ∃ R, Safe C A U δ R := by
  obtain ⟨γ,lt,cover⟩ := a.gap δ hδ
  have hd := a.ord.mem (a.sub δ hδ)
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z hd
  obtain ⟨K,lower⟩ := ZF.v_exists_l I Z (hd.mem lt)
  obtain ⟨R,hr,ur,kr⟩ := v_joint_bound_l I rank (a.support δ V hδ rank)
    (ZF.v_mem_l I Z lower rank lt)
  exact ⟨R,ur,⟨V,rank,hr⟩,fun ε hε eδ W ew D dw =>
    kr D (v_subset_mem_l I lower (ZF.v_mem_l I Z ew lower (cover ε hε eδ)) dw)⟩

end Heights

structure Book (w A U T G : M.Domain) : Prop where
  tables : ∃ B, M.IsSetFunctionFromTo I T A B
  guards : ∃ B, M.IsSetFunctionFromTo I G A B
  data : ∀ δ r, Rd_entry_d δ r T → Co_package_d I w δ r
  protect : ∀ δ R, Rd_entry_d δ R G → Safe C A U δ R

variable {C}
theorem Heights.book (hw : M.IsOmega w) (a : Heights C w A U Λ) :
    ∃ T G, Book C w A U T G := by
  let φ : BinarySchema 1 := ⟨closedₛ co_package_m (𝒞 := kpair_convention_l)
    (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have read δ r : φ.denote ρ δ r ↔ Co_package_d I w δ r := by
    simp only [φ,schema_eval,co_package_sat_l I k]; rfl
  obtain ⟨B,T,t,select⟩ := ZFC.collect_choice_l I C φ ρ A (by
    intro δ hδ
    obtain ⟨r,hr⟩ := co_package_exists_l C hw (a.wood δ hδ)
    exact ⟨r,(read δ r).mpr hr⟩)
  let ψ : BinarySchema 2 := ⟨closedₛ safe_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let τ : Env M 2 := ⟨fun i => [A,U].get i,fun _ => U⟩
  have r δ R : ψ.denote τ δ R ↔ Safe C A U δ R := by
    simp only [ψ,schema_eval,safe_sat_l C]; rfl
  obtain ⟨D,G,g,pick⟩ := ZFC.collect_choice_l I C ψ τ A (by
    intro δ hδ
    obtain ⟨R,hR⟩ := a.safe hδ
    exact ⟨R,(r δ R).mpr hR⟩)
  exact ⟨T,G,⟨B,t⟩,⟨D,g⟩,fun δ q e => (read δ q).mp (select δ q e),
    fun δ q e => (r δ q).mp (pick δ q e)⟩

theorem Book.advance (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (high : M.mem w χ)
    (her : H_d I χ H) (book : Book C w A U T G)
    (hX : Bh_elem_d I w H X) (count : M.CardinalLessOrEqual I X w)
    (wx : M.mem w X) (tx : M.mem T X) (gx : M.mem G X) (dx : M.mem δ X) (da : M.mem δ A) :
    ∃ Y, Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
      (∀ z, M.mem z U → (M.mem z Y ↔ M.mem z X)) ∧
      (∀ ε, M.mem ε A → M.mem ε δ → ∀ W, V_d I ε W →
        ∀ z, M.MemberSubset z W → (M.mem z Y ↔ M.mem z X)) ∧
      Catches C w Y δ := by
  obtain ⟨c,R,d,S,model,sub,elem⟩ := hX
  obtain ⟨_,table⟩ := book.tables
  obtain ⟨_,guard⟩ := book.guards
  obtain ⟨r,_,er⟩ := table.2.2 δ da
  obtain ⟨P,_,ep⟩ := guard.2.2 δ da
  have rv := mh_function_value_mem_l Z hw (ZF.h_transitive_l I Z her) model sub elem tx dx
    (fn0_of_function_l k table) er
  have pv := mh_function_value_mem_l Z hw (ZF.h_transitive_l I Z her) model sub elem gx dx
    (fn0_of_function_l k guard) ep
  obtain ⟨small,q,inside,lim,rank,power,select,ready,reply⟩ := book.data δ r er
  have all := ch_countable_subset_l C hw reg high her model sub elem wx rv small
  obtain ⟨up,⟨V,hv,pin⟩,safe⟩ := book.protect δ P ep
  have pm : M.mem P (q 0) := Eq.mp (congrArg (M.mem P) (ZF.v_unique_l I Z hv rank)) pin
  obtain ⟨Y,elemY,countY,xy,keep,capture⟩ := cs_close_l C hw reg high her lim rank
    select ready reply ⟨c,R,d,S,model,sub,elem⟩ count wx (all _ (inside 4)) pv pm
  refine ⟨Y,elemY,countY,xy,fun z hz => keep z (up z hz),
    fun ε hε lt W ew z sz => keep z (safe ε hε lt W ew z sz),?_⟩
  intro V vh
  exact (ZF.v_unique_l I Z rank vh) ▸ capture

#print axioms Heights.book
#print axioms Book.advance
end UltimateL.Intro.WeakCollapse.Steel67
