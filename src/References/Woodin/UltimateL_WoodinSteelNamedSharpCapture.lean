import UltimateL_WoodinSteelNamedSharpReduction
import UltimateL_WoodinGHSeedFiniteColumns
import YesMetaZFC.SetTheory.InnerModel.Relative.RealCapture
/-! The C-named Jensen hull in Steel 6.4. The bound is computed from the
actual real carrier in the comparison ground; C is an arbitrary subset of
that carrier, not an ordinal or a real code. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 1500000 in
theorem named_seed_size {w R C S μ : M.Domain} (real : Baire_d I w R)
    (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S) :
    M.CardinalLessOrEqual I S μ := by
  obtain ⟨U,tc⟩ := ZF.tc_exists_l I Z R
  have ru : M.MemberSubset R U := fun x xr => tc.1 R tc.2.1 x xr
  have ub := tc_reals_bound_l CM real.1 inf (fun r hr => fn0_of_function_l K ((real.2 r).mp hr)) small tc
  obtain ⟨p,_,_,_,_,sup,_⟩ := gh_seed_fin_extension Z cr s tc.1 ru
  obtainₛ U0,u0 := ⟪U ∪ {C}⟫
  obtainₛ U1,u1 := ⟪U0 ∪ {R}⟫
  obtainₛ U2,u2 := ⟪U1 ∪ {p}⟫
  have sub : M.MemberSubset S U2 := by
    intro x hx
    apply (u2 x).mpr
    rcases sup _ hx with h|h|h|h
    · exact .inl ((u1 x).mpr (.inl ((u0 x).mpr (.inl h))))
    · exact .inl ((u1 x).mpr (.inl ((u0 x).mpr (.inr h))))
    · exact .inl ((u1 x).mpr (.inr h))
    · exact .inr h
  obtain ⟨j,jf⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨g,gf⟩ := ZF.infinite_insert_l I Z real.1 inf
    (ZF.infinite_insert_l I Z real.1 inf (ZF.infinite_insert_l I Z real.1 inf ub u0) u1) u2
  exact ZF.exists_compositionInjection Z I jf gf

set_option maxHeartbeats 1500000 in
theorem named_real_set_captured {w R C S μ δ X A : M.Domain} (real : Baire_d I w R)
    (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)
    (δc : M.IsCardinal I δ) (μδ : M.mem μ δ) (stage : Relative.Ja_value_d S δ X)
    (ar : M.MemberSubset A R) (con : La_d S A) : M.mem A X := by
  have sb := named_seed_size CM real inf small cr s
  obtainₛ T,ins := ⟪S ∪ {S}⟫
  obtainₛ P,ins' := ⟪T ∪ {A}⟫
  have ts : M.MemberSubset S P := fun x hx => (ins' x).mpr (.inl ((ins x).mpr (.inl hx)))
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := s
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tp : M.TransitiveSet P := by
    intro x hx y hy
    rcases (ins' x).mp hx with h|rfl
    · exact ((ins x).mp h).elim (fun xs => ts _ (s.transitive x xs y hy)) (fun e => ts _ (e ▸ hy))
    · exact ts _ (s.transitive R rs y (ar y hy))
  have sp := (ins' S).mpr (.inl ((ins S).mpr (.inr rfl)))
  have ap := (ins' A).mpr (.inr rfl)
  have pb := ZF.infinite_insert_l I Z real.1 inf (ZF.infinite_insert_l I Z real.1 inf sb ins) ins'
  obtain ⟨α,Y,aδ,lev,ay⟩ := la_capture_l CM real.1 inf δc μδ tp sp ap pb con
  exact Relative.ja_mono_l S (ZF.models_kpi_l Z) (δc.1.transitive.memberSubset aδ) lev stage A ay

#print axioms named_seed_size
#print axioms named_real_set_captured
end UltimateL.Intro.RankMarker.SteelCaseTwo
