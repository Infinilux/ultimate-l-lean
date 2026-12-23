import UltimateL_WoodinGHReadyODConcentration
import UltimateL_WoodinGHReadyUniformRoots
import UltimateL_WoodinGHLeastOriginalRootLayer
import UltimateL_WoodinGHOmegaBlocks

/-! An internal relation of genuine ready-layer witnesses for the original
fixed decoder. AD+DC bounds the first hits at any uncountable regular
cut, without any upward-absoluteness assumption on that decoder. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhRootAt (S x β : M.Domain) : Prop :=
  ∃ T, Ja_d (M := M) S β T ∧ M.TransitiveSet T ∧
    (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧ GhNativeRootDecoder (M := M) T x decode

noncomputable def ghRootAt_m {n} (S x β : Term n) : Formula 1 n :=
  ghActualRootFormula.bind (fun i => [β,x,S].get i)

theorem ghRootAt_m_freeClosed {n} (S x β : Term n)
    (a : S.freeSupport = []) (b : x.freeSupport = []) (c : β.freeSupport = []) :
    (ghRootAt_m S x β).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed (fun i => [β,x,S].get i)
    (Fin.cases c (Fin.cases b (Fin.cases a (fun i => i.elim0)))) _).mpr ghActualRootFormula_closed

include Z in
theorem ghRootAt_sat_l {n} (ρ : Env M n) (S x β : Term n) :
    Formula.satisfies ρ (ghRootAt_m S x β) ↔ GhRootAt (M := M) (S.eval ρ) (x.eval ρ) (β.eval ρ) := by
  have h := gh_actual_root_schema_read Z (S.eval ρ) (x.eval ρ) (β.eval ρ)
  simp only [schema_read,ghActualRootSchema] at h
  unfold ghRootAt_m
  rw [Formula.satisfies_bind]
  refine Iff.trans ?_ h
  exact Formula.closed_env_l _ ghActualRootFormula_closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

include Z in
theorem gh_real_root_relation (R θ S : M.Domain) :
    ∃ P, ∀ x β, Rd_entry_d x β P ↔ M.mem x R ∧ M.mem β θ ∧ GhRootAt (M := M) S x β := by
  obtainₛ W,un := ⟪R ∪ θ⟫
  obtainₛ P,_rel,p := ⟪x,β ∈ W | x ∈ R ∧ β ∈ θ ∧ ghRootAt_sat_l(S,x,β)⟫ using J
  exact ⟨P,fun x β => (p x β).trans ⟨fun h => h.2.2,fun h =>
    ⟨(un x).mpr (.inl h.1),(un β).mpr (.inr h.2.1),h⟩⟩⟩

def GhFirstRootAt (S x β : M.Domain) : Prop :=
  GhRootAt (M := M) S x β ∧ ∀ γ, M.mem γ β → ¬ GhRootAt (M := M) S x γ

set_option maxHeartbeats 1600000 in
/-- Every OD real which has any hit below the regular uncountable
cut has its first hit below a single strictly smaller cut. -/
theorem gh_first_roots_bounded {w R κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ) (S : M.Domain) :
    ∃ τ, M.mem τ κ ∧ ∀ x, M.mem x R → Od_d x →
      (∃ β, M.mem β κ ∧ GhRootAt (M := M) S x β) →
        ∃ β, M.mem β τ ∧ GhFirstRootAt (M := M) S x β := by
  have ok := reg.isCardinal.1
  obtain ⟨P,p⟩ := gh_real_root_relation Z R κ S
  obtainₛ D,d := ⟪x ∈ R | Od_d(x) ∧ ∃ β ∈ κ, rd_entry0_sat_l(x,β,P)⟫
  have le := gh_od_reals_countable Z real ad dc (D := D)
    (fun x h => ((d x).mp h).1) (fun x h => ((d x).mp h).2.1)
  obtainₛ (point) F,ff,read := ⟪x ∈ D ↦ β ∈ κ | β ∈ κ ∧ rd_entry0_sat_l(x,β,P) ∧
    ∀ γ ∈ β, ¬ rd_entry0_sat_l(x,γ,P)⟫ using J
  case total =>
    intro x xd
    obtain ⟨_,_,b,bk,hit⟩ := (d x).mp xd
    obtainₛ L,l := ⟪β ∈ κ | rd_entry0_sat_l(x,β,P)⟫
    obtain ⟨a,al,min⟩ := KP.mem_minimal_exists_d K ⟨b,(l b).mpr ⟨bk,hit⟩⟩
    obtain ⟨ak,xa⟩ := (l a).mp al
    exact ⟨a,ak,xa,fun t ta xt => min t ((l t).mpr ⟨ok.transitive a ak t ta,xt⟩) ta⟩
  case unique =>
    rintro x _ a b ⟨ak,xa,am⟩ ⟨bk,xb,bm⟩
    rcases ok.compare_eq_l Z.1 ak bk with eq|lt|lt
    · exact eq
    · exact (bm a lt xa).elim
    exact (am b lt xb).elim
  obtain ⟨τ,tk,bound⟩ := gh_small_assignment_bound Z reg wk le (fn0_of_function_l K ff)
  refine ⟨τ,tk,?_⟩
  rintro x xr ox ⟨b,bk,hit⟩
  have xd := (d x).mpr ⟨xr,ox,b,bk,(p x b).mpr ⟨xr,bk,hit⟩⟩
  obtain ⟨a,ak,xa⟩ := ff.2.2 x xd
  obtain ⟨_,_,yes,min⟩ := (read x a).mp xa
  exact ⟨a,bound x a xa,((p x a).mp yes).2.2,fun t ta test =>
    min t ta ((p x t).mpr ⟨xr,ok.transitive a ak t ta,test⟩)⟩

#print axioms gh_real_root_relation
#print axioms gh_first_roots_bounded
end UltimateL.Intro.RankMarker
