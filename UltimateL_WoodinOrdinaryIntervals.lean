import UltimateL_WoodinProductLevyBlocks
import UltimateL_WoodinTailDensity
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-!
# The canonical partition for a countable cofinal sequence of cardinals

For an internal sequence A of uncountable cardinals, cut n just above
all coordinates with indices i<n. Thus cut 0 = 0 and cut (i+1) =
A(i)+1. The least row containing each address is found internally.
This works even when the ground's natural numbers are nonstandard.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}}

/-- The input consists only of the standard structural data on A.
There are no forcing diagrams among these hypotheses. -/
structure Ladder (Z : M.Models ZF) (w δ A : M.Domain) : Prop where
  omega : M.IsOmega w
  height : M.IsOrdinal δ
  seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) A w δ
  card : ∀ i κ, Entry_d M i κ A → M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) w κ
  strict : ∀ i j κ μ, M.mem i j → Entry_d M i κ A → Entry_d M j μ A → M.mem κ μ
  cofinal : ∀ γ, M.mem γ δ → ∃ i κ, Entry_d M i κ A ∧ M.mem γ κ

set_predicate CoversAddr / coversAddr_m (A i γ) in M :=
  ⟪∃ κ, entry_sat_l(i,κ,A) ∧ (γ ∈ κ ∨ Formula.satisfies_extensionalEq_iff_eq(γ,κ))⟫

set_predicate Before / before_m (A n γ) in M :=
  ⟪∃ i ∈ n, ∃ κ, entry_sat_l(i,κ,A) ∧ (γ ∈ κ ∨ Formula.satisfies_extensionalEq_iff_eq(γ,κ))⟫

set_predicate Cut / cut_m (A n α) in M :=
  ⟪∀ γ, γ ∈ α ↔ Before(A,n,γ)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A : M.Domain} (a : Ladder Z w δ A)
include a

theorem Ladder.cuts : ∃ α : M.Domain → M.Domain,
    ∀ n, M.mem n w → M.mem (α n) δ ∧ Cut (M:=M) A n (α n) := by
  have zf := Z
  have point (n : M.Domain) : ∃ b, M.mem n w → M.mem b δ ∧ Cut (M:=M) A n b := by
    obtainₛ b,read := ⟪γ ∈ δ | Before(A,n,γ)⟫
    have cut : Cut A n b := by
      intro γ
      refine (read γ).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
      obtain ⟨_,_,κ,ik,h⟩ := h
      have kd := a.seq.output_mem_of_pairMember ik
      exact h.elim (a.height.transitive κ kd γ) (fun e => e.symm ▸ kd)
    refine ⟨b,fun hn => ⟨?_,cut⟩⟩
    obtain ⟨μ,md,nμ⟩ := a.seq.2.2 n hn
    have sub : M.MemberSubset b μ := by
      intro γ hb
      obtain ⟨i,lt,κ,ik,h⟩ := (cut γ).mp hb
      have km := a.strict i n κ μ lt ik nμ
      exact h.elim ((a.height.mem md).transitive κ km γ) (fun e => e.symm ▸ km)
    have tr : M.TransitiveSet b := by
      intro γ hb x hx
      obtain ⟨i,lt,κ,ik,h⟩ := (cut γ).mp hb
      exact (cut x).mpr ⟨i,lt,κ,ik,.inl (h.elim
        (fun gk => (a.card i κ ik).1.1.transitive γ gk x hx) (fun e => e ▸ hx))⟩
    have ob := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
      (fun γ hb => (a.height.mem md).mem (sub γ hb))
    exact KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) ob (a.height.mem md)
      sub a.height.transitive md
  exact Classical.axiomOfChoice point

omit a in
theorem Cut.mono {n m β γ : M.Domain} (cn : Cut (M:=M) A n β) (cm : Cut (M:=M) A m γ)
    (nm : M.MemberSubset n m) : M.MemberSubset β γ := by
  intro z zb
  obtain ⟨i,in',κ,ik,h⟩ := (cn z).mp zb
  exact (cm z).mpr ⟨i,nm i in',κ,ik,h⟩

theorem Ladder.next {i j α β κ : M.Domain} (ij : M.SuccessorOf j i)
    (ik : Entry_d M i κ A) (ci : Cut (M:=M) A i α) (cj : Cut (M:=M) A j β) :
    M.MemberSubset α κ ∧ M.SuccessorOf β κ := by
  have sub : M.MemberSubset α κ := by
    intro z ha
    obtain ⟨n,lt,μ,nm,h⟩ := (ci z).mp ha
    have mk := a.strict n i μ κ lt nm ik
    exact h.elim ((a.card i κ ik).1.1.transitive μ mk z) (fun e => e.symm ▸ mk)
  refine ⟨sub,fun z => ?_⟩
  constructor
  · intro hb
    obtain ⟨n,lt,μ,nm,h⟩ := (cj z).mp hb
    rcases (ij n).mp lt with ni|ni
    · exact .inl (sub z ((ci z).mpr ⟨n,ni,μ,nm,h⟩))
    · have eq := Z.1.eq_of_same_members n i ni
      subst n
      have e := a.seq.1.2 i μ κ nm ik
      subst μ
      exact h.elim Or.inl (fun e => .inr (by subst z; intro; rfl))
  · intro h
    exact (cj z).mpr ⟨i,ij.predecessor_mem,κ,ik,h.imp_right (Z.1.eq_of_same_members z κ)⟩

theorem Ladder.locate {α : M.Domain → M.Domain} (cuts : ∀ n, M.mem n w → Cut A n (α n))
    {γ : M.Domain} (gd : M.mem γ δ) :
    ∃ i, M.mem i w ∧ ¬ M.mem γ (α i) ∧
      ∀ j, M.SuccessorOf j i → M.mem j w → M.mem γ (α j) := by
  have zf := Z
  obtainₛ D,rd := ⟪i ∈ w | CoversAddr(A,i,γ)⟫
  obtain ⟨n,κ,nk,gk⟩ := a.cofinal γ gd
  have nd := (rd n).mpr ⟨a.seq.input_mem_of_pairMember nk,κ,nk,.inl gk⟩
  obtain ⟨i,id,least⟩ := (a.omega.isOrdinal (ZF.modelsKP Z)).least_eq_l Z.1
    (fun k hk => ((rd k).mp hk).1) ⟨n,nd⟩
  obtain ⟨iw,μ,im,gm⟩ := (rd i).mp id
  refine ⟨i,iw,?_,fun j succ jw => (cuts j jw γ).mpr ⟨i,succ.predecessor_mem,μ,im,gm⟩⟩
  intro gi
  obtain ⟨j,ji,b',jl,gl⟩ := (cuts i iw γ).mp gi
  have jw := (a.omega.isOrdinal (ZF.modelsKP Z)).transitive i iw j ji
  rcases least j ((rd j).mpr ⟨jw,b',jl,gl⟩) with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ ji)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) i
      ((a.omega.members_areOrdinals (ZF.modelsKP Z) i iw).transitive j ji i lt)

#print axioms Ladder.cuts
#print axioms Ladder.next
#print axioms Ladder.locate
end UltimateL.Intro.WeakCollapse.ProductLevy


