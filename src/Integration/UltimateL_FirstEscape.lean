import UltimateL_WeakCollapseTransfer
import UltimateL_Intro_WeakQuery

/-! # Eliminating the ordinal parameter from a failure of the trace

In L(Γ,ℝ) take the first ordinal code for a subset of ℝ outside Γ
with the indicated parameter B. Use ℝ itself if there is no such code.
The resulting operation uses one fixed formula and has no ordinal input.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open InnerModel.Relative
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R Γ B q A S : M.Domain}

set_predicate Escapes / escapes_m (R Γ B q) in M using Z :=
  ⟪∃ A, OneCode(Γ,B,q,A) ∧ A ⊆ R ∧ ¬ A ∈ Γ⟫

set_predicate FirstEscape / firstEscape_m (R Γ B q) in M using Z :=
  ⟪Formula.satisfies_isOrdinal_iff(q) ∧ Escapes(R,Γ,B,q) ∧ ∀ t ∈ q, ¬ Escapes(R,Γ,B,t)⟫

set_predicate SelectedSet / selectedSet_m (R Γ B A) in M using Z :=
  ⟪(∃ q, FirstEscape(R,Γ,B,q) ∧ OneCode(Γ,B,q,A)) ∨
    ((∀ q, ¬ FirstEscape(R,Γ,B,q)) ∧ Formula.satisfies_extensionalEq_iff_eq(A,R))⟫

theorem first_exists (oq : M.IsOrdinal q) (bad : Escapes Z R Γ B q) :
    ∃ t, FirstEscape Z R Γ B t := by
  by_cases h : ∃ t, M.mem t q ∧ Escapes Z R Γ B t
  · obtainₛ D,read := ⟪t ∈ q | Escapes(R,Γ,B,t)⟫
    obtain ⟨t,ht,b⟩ := h
    obtain ⟨r,hr,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨t,(read t).mpr ⟨ht,b⟩⟩
    obtain ⟨rq,er⟩ := (read r).mp hr
    exact ⟨r,oq.mem rq,er,fun y yr ey =>
      least y ((read y).mpr ⟨oq.transitive _ rq _ yr,ey⟩) yr⟩
  · exact ⟨q,oq,bad,fun t ht et => h ⟨t,ht,et⟩⟩

theorem first_unique {t} (a : FirstEscape Z R Γ B q) (b : FirstEscape Z R Γ B t) :
    q = t := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) a.1 b.1 with eq | lt | gt
  · exact eq
  · exact (b.2.2 q lt a.2.1).elim
  · exact (a.2.2 t gt b.2.1).elim

theorem selected_exists (R Γ B : M.Domain) : ∃ A, SelectedSet Z R Γ B A := by
  by_cases h : ∃ q, FirstEscape Z R Γ B q
  · obtain ⟨t,ht⟩ := h
    obtain ⟨a,code,_⟩ := ht.2.1
    exact ⟨a,.inl ⟨t,ht,code⟩⟩
  · exact ⟨R,.inr ⟨fun t ht => h ⟨t,ht⟩,rfl⟩⟩

theorem selected_unique {A'} (a : SelectedSet Z R Γ B A) (b : SelectedSet Z R Γ B A') :
    A = A' := by
  rcases a with ⟨t,f,ct⟩ | ⟨none,rfl⟩ <;> rcases b with ⟨r,g,cr⟩ | ⟨no,rfl⟩
  · exact code_unique Z ct ((first_unique Z g f) ▸ cr)
  · exact (no _ f).elim
  · exact (none _ g).elim
  · rfl

theorem selected_sub (a : SelectedSet Z R Γ B A) : M.MemberSubset A R := by
  rcases a with ⟨t,f,c⟩ | ⟨_,rfl⟩
  · obtain ⟨b,code,sub,_⟩ := f.2.1
    exact code_unique Z code c ▸ sub
  · exact fun _ h => h

variable (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive

/-- Membership in Γ is tested on the original parameter Γ.
There is no assumption about how the relative model computes UB. -/
def SingleTest (P : M.Domain → Prop) : Prop :=
  ∀ b : L.Domain, L.mem b (gamma Z s) →
    ∀ a, SelectedSet W (s.real Z) (gamma Z s) b a → P a.val

theorem selected_subset {b a : L.Domain}
    (h : SelectedSet W (s.real Z) (gamma Z s) b a) : M.MemberSubset a.val R := by
  have j := la_inner_l Z s.transitive
  exact (image_subset_iff_l _ j.inj j.full).mpr (selected_sub W h)

include real good in
theorem trace_iff_single :
    Trace (M := M) R Γ ↔ SingleTest Z s (UniversalBaire (M := M) w R) := by
  rw [trace_iff_queries Z real good s,all_iff Z real good s]
  constructor
  · exact fun h _ _ a ha => h a.val (selected_subset Z s ha) a.property
  · intro test A' sub la
    apply Classical.byContradiction
    intro fail
    let a : L.Domain := ⟨A',la⟩
    obtain ⟨b,hb,t,ot,code⟩ := internal_single Z real good s a
    have bad : Escapes W (s.real Z) (gamma Z s) b t :=
      ⟨a,code,fun y hy => sub _ hy,fun mem => fail ((good A').mp mem).2⟩
    obtain ⟨r,first⟩ := first_exists W ot bad
    obtain ⟨d,ev,_,out⟩ := first.2.1
    have pick : SelectedSet W (s.real Z) (gamma Z s) b d := .inl ⟨r,first,ev⟩
    exact out ((good d.val).mpr ⟨selected_subset Z s pick,test b hb d pick⟩)

section Small
variable (c : Context.{u})
local_alias "Z₀" => ZFC.models_zf_l c.C
local_alias "I₀" => pairs c.C
variable {r t V T : c.M.Domain}
    (hr : Baire_d I₀ c.w r) (ht : TopGamma (M := c.M) c.w r t)
    (seed : Seed (M := c.M) t r T)
    (rank : V_d I₀ c.δ V)

include hr rank in
theorem real_space_small : c.M.mem c.w V ∧ c.M.mem r V := by
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have low := ZF.v_ordinal_mem_l I₀ Z₀ rank (hw.eq_l Z₀.1 c.omega ▸ wd : c.M.mem c.w c.δ)
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z₀ I₀ c.w c.w
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z₀ D
  have d := ZF.v_product_mem_l I₀ Z₀ rank lim low low prod
  refine ⟨low,v_subset_mem_l I₀ rank (v_power_mem_l I₀ rank lim d pow) ?_⟩
  intro x hx
  exact (pow x).mpr fun y hy => (prod y).mpr ((fn0_of_function_l (ZF.modelsKP Z₀)
    ((hr.2 x).mp hx)).1 y hy)

include hr ht rank in
theorem trace_iff_small :
    Trace (M := c.M) r t ↔ SingleTest Z₀ seed (fun a => RankUB (M := c.M) c.w r a V) := by
  rw [trace_iff_single Z₀ hr ht seed]
  obtain ⟨lw,lr⟩ := real_space_small c hr rank
  constructor
  · exact fun h b hb a ha X _ τ _ f _ => h b hb a ha X τ f
  · intro h b hb a ha
    exact ub_of_supercompact_tests c.C c.sc rank lw lr
      (v_subset_mem_l I₀ rank lr (selected_subset Z₀ seed ha)) (h b hb a ha)

end Small

theorem derives_iff_small :
    Derives ZFC weakSentence ↔ ∀ (c : Context.{0}) (r t V T : c.M.Domain),
      Baire_d (pairs c.C) c.w r → TopGamma (M := c.M) c.w r t →
      V_d (pairs c.C) c.δ V → ∀ seed : Seed (M := c.M) t r T,
        SingleTest (ZFC.models_zf_l c.C) seed (fun a => RankUB (M := c.M) c.w r a V) := by
  rw [derives_iff_ground]
  constructor
  · intro h c r t V T hr ht rank seed
    exact (trace_iff_small c hr ht seed rank).mp
      ((trace_iff (ZFC.models_zf_l c.C) hr ht).mp (h c))
  · intro h c
    let z := ZFC.models_zf_l c.C
    obtain ⟨r,hr⟩ := baire_exists_l (pairs c.C) z c.omega
    obtain ⟨t,ht⟩ := topGamma_exists z c.w r
    obtain ⟨T,seed⟩ := seed_exists z t r
    obtain ⟨w₀⟩ := window_exists c c.woodin
    exact (trace_iff z hr ht).mpr ((trace_iff_small c hr ht seed w₀.rank).mpr
      (h c r t w₀.V T hr ht w₀.rank seed))

end UltimateL.Intro.WeakCollapse
