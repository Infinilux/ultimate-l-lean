import UltimateL_Intro_WeakSingle

/-!
# A uniform test for the missing weak-sealing assertion

Fix N = L(Γ,ℝ). One *fixed* membership formula in N, with one
arbitrary ordinal and one UB set as inputs in addition to Γ itself,
suffices to generate all its sets of reals. A response tree for each
such query and each continuous preimage would prove the weak input.
The construction of those trees after the collapse remains open.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {w R Γ A X τ f S x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {E q : M.Domain}

set_predicate Query / query_m (Γ E q x) in M using Z :=
  ⟪∃ Y, OneCode(Γ,E,q,Y) ∧ x ∈ Y⟫

set_predicate Output / output_m (R Γ E q A) in M using Z :=
  ⟪∀ y, y ∈ A ↔ y ∈ R ∧ Query(Γ,E,q,y)⟫

theorem output_exists (R' Γ' E' q' : M.Domain) :
    ∃ A', Output Z R' Γ' E' q' A' := by
  obtainₛ D,hd := ⟪y ∈ R' | Query(Γ',E',q',y)⟫
  exact ⟨D,hd⟩

theorem output_of_code (h : OneCode Z Γ E q A) (sub : M.MemberSubset A R) :
    Output Z R Γ E q A := by
  intro y
  refine ⟨fun hy => ⟨sub _ hy,A,h,hy⟩,?_⟩
  rintro ⟨_,D,hD,yd⟩
  exact (code_unique Z hD h) ▸ yd

section Uniform
variable (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S)
local_alias "N" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive

def AllOutputs (P : M.Domain → Prop) : Prop :=
  ∀ b : N.Domain, N.mem b (gamma Z s) → ∀ o, N.IsOrdinal o →
    ∀ a, Output W (s.real Z) (gamma Z s) b o a → P a.val

include real good in
theorem all_iff (P : M.Domain → Prop) :
    AllOutputs Z s P ↔ ∀ A', M.MemberSubset A' R → La_d S A' → P A' := by
  have j := la_inner_l Z s.transitive
  constructor
  · intro all A' sub h
    let a : N.Domain := ⟨A',h⟩
    obtain ⟨b,hb,o,ho,ev⟩ := internal_single Z real good s a
    exact all b hb o ho a (output_of_code W ev (fun y hy => sub _ hy))
  · intro hp b _ o _ a out
    have sub : N.MemberSubset a (s.real Z) := fun y hy => ((out y).mp hy).1
    exact hp _ ((image_subset_iff_l _ j.inj j.full).mpr sub) a.property

include real good in
theorem trace_iff_queries :
    Trace (M := M) R Γ ↔ AllOutputs Z s (UniversalBaire (M := M) w R) := by
  rw [all_iff Z real good s]
  constructor
  · rintro ⟨p,T,pair,tc,law⟩ A' sub la
    have t : Seed (M := M) Γ R T := ⟨p,fun x' => (pair x').trans or_comm,tc⟩
    obtain rfl := t.unique Z s
    exact ((good A').mp ((law A').mpr ⟨sub,la⟩)).2
  · intro ub
    have hl := s.contains_left Z
    have tr := s.transitive
    obtain ⟨p,pair,tc⟩ := s
    refine ⟨p,S,fun y => (pair y).trans or_comm,tc,?_⟩
    intro A'
    exact ⟨fun h => ⟨((good A').mp h).1,la_transitive_l S (ZF.models_kpi_l Z) tr hl h⟩,
      fun h => (good A').mpr ⟨h.1,ub _ h.1 h.2⟩⟩

def ResponseTests (n : M.Domain) : Prop :=
  AllOutputs Z s fun A' => ∀ X' τ' f', Topology (M := M) X' τ' →
    Continuous (M := M) n R X' τ' f' → (∃ x', M.mem x' X') →
    Responses (M := M) n R A' X' τ' f'

include real good in
theorem trace_of_responses (C : M.Models ZFC) (tests : ResponseTests Z s w) :
    Trace (M := M) R Γ := by
  apply (trace_iff_queries Z real good s).mpr
  exact fun b hb o ho a out => ub_of_responses C real.1 (tests b hb o ho a out)

end Uniform

/-- The remaining construction: build response trees for these queries
in the actual Lévy extension. It is not supplied by the game criterion. -/
def Generate (c : Context.{u}) : Prop :=
  ∀ h : Collapse c, let D := Collapse.extension c h
    let L := Collapse.zf c h
    ∀ w' R' Γ' : D.Domain, Baire_d (kp_pair_l (ZF.modelsKP L)) w' R' →
      TopGamma (M := D) w' R' Γ' →
      ∃ T : D.Domain, ∃ s : Seed (M := D) Γ' R' T, ResponseTests L s w'

theorem test_of_generate (c : Context.{u}) (gen : Generate c) : Test c := by
  intro h w' R' Γ' real good
  obtain ⟨T,t,tree⟩ := gen h w' R' Γ' real good
  have C := preserves_zfc_l (h.levy.poset _) c.C h.generic
  exact trace_of_responses (Collapse.zf c h) real good t C tree

theorem weak_of_generate (gen : ∀ c : Context.{0}, Generate c) :
    Derives ZFC weakSentence :=
  weak_iff_derives.mp (fun c => test_of_generate c (gen c))

theorem weak_wf_of_generate (gen : ∀ c : Context.{u}, WellFounded c.M.mem → Generate c)
    (C : M.Models ZFC) (wf : WellFounded M.mem) :
    M.SatisfiesSentence weakSentence :=
  sentence_wf_iff.mp (fun c hc => test_of_generate c (gen c hc)) _ C wf

end UltimateL.Intro.WeakCollapse
