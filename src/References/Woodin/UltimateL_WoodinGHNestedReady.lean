import UltimateL_WoodinGHNestedValues
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
import UltimateL_WoodinGHReadyDecoderSupport
import UltimateL_WoodinGHReadyRootSpectrum
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R x q : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)

include real dc seed lev ready in
/-- There are countable-cofinality cuts with full native readiness
arbitrarily high up to and including the given level. The alternatives
explicitly identify membership in the original level or equality to it. -/
theorem gh_nested_ready (ak : M.mem a β) :
    ∃ γ T, ((γ = β ∧ T = U) ∨ (M.mem γ β ∧ M.mem T U)) ∧
      M.IsCofinality J w γ ∧ M.mem a γ ∧ M.mem w γ ∧ M.IsLimitOrdinal γ ∧
      Ja_d (M:=M) S γ T ∧ M.TransitiveSet T ∧ Rd_closed_d T ∧
      ∃ st : M.mem S T, GhReadyAt (M:=M) S T st := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have wk := gh_native_ready_above_omega Z real seed lev tu su ready
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su
    (fun i ik => ((ord i).mp ik).1) ready.2.1
  obtain ⟨γ,less,cf,wg,ag,gl,cl⟩ := gh_nested_limit Z real.1 dc tr lim wk ak lev ord cross
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ γ
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have v : Ja_d (M:=M) S γ T := ⟨gl.1,jt⟩
  refine ⟨γ,T,?_,cf,ag,wg,gl,v,ja_transitive_l S P₀ tr jt,plain_jensen_limit_rud Z gl v,
    gh_nested_values Z gl v cl tr real wg rs⟩
  rcases less with rfl|lt
  · exact .inl ⟨rfl,ja_value_unique_l S P₀ jt lev.2⟩
  exact .inr ⟨lt,ja_mem_l S P₀ lt jt lev.2⟩

include real dc seed lev ready in
/-- A prescribed successful q, not merely the existence of some
ordinal code, is retained at the chosen cut above a prescribed a. -/
theorem gh_nested_fixed_root (ak : M.mem a β) (hit : GhFixedHit (M:=M) U q x) :
    ∃ γ T, ((γ = β ∧ T = U) ∨ (M.mem γ β ∧ M.mem T U)) ∧
      M.IsCofinality J w γ ∧ M.mem a γ ∧ M.mem w γ ∧ M.IsLimitOrdinal γ ∧
      Ja_d (M:=M) S γ T ∧ M.TransitiveSet T ∧ Rd_closed_d T ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      GhFixedHit (M:=M) T q x ∧ GhNativeRootDecoder (M:=M) T x decode := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have wk := gh_native_ready_above_omega Z real seed lev tu su ready
  obtain ⟨b,bk,L,jl,wl,_,_,keep⟩ := gh_fixed_hit_support Z lim tr lev real.1 ((ord w).mp wk).1 hit
  obtain ⟨d,dk,ad,bd,_⟩ := gh_nested_larger Z lim tr ak bk
  obtain ⟨γ,T,less,cf,dg,wg,gl,jt,tt,rt,good⟩ := gh_nested_ready Z real dc seed lev su ready dk
  have lt := ja_mono_l S P₀ (gl.1.transitive b (gl.1.transitive d dg b bd)) jl.2 jt.2
  have sub : M.MemberSubset T U := by
    rcases less with ⟨_,rfl⟩|⟨gk,_⟩
    · exact fun _ => id
    · exact ja_mono_l S P₀ (lim.1.transitive γ gk) jt.2 lev.2
  have saved := keep T lt sub tt rt
  exact ⟨γ,T,less,cf,gl.1.transitive d dg a ad,wg,gl,jt,tt,rt,good,saved,
    (gh_fixed_hit_exists Z tt rt real.1 (lt w wl)).mpr ⟨q,saved⟩⟩

include real dc seed in
theorem gh_nested_root_cofinal (ak : M.mem a β) (root : GhRootAt (M:=M) S x β) :
    ∃ γ, (γ = β ∨ M.mem γ β) ∧ M.IsCofinality J w γ ∧ M.mem a γ ∧ GhRootAt (M:=M) S x γ := by
  obtain ⟨U,ju,tu,⟨su,ready⟩,dec⟩ := root
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z ju tu su ready
  have wk := gh_native_ready_above_omega Z real seed ju tu su ready
  obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z tu (plain_jensen_limit_rud Z lim ju)
    real.1 ((ord w).mp wk).1).mp dec
  obtain ⟨γ,T,less,cf,ag,_,_,jt,tt,_,good,_,saved⟩ := gh_nested_fixed_root Z real dc seed ju su ready ak hit
  exact ⟨γ,less.imp And.left And.left,cf,ag,T,jt,tt,good,saved⟩

include real dc seed in
/-- For each individual seed, the FIRST actual successful Jensen
height of the original decoder necessarily has cofinality omega. -/
theorem gh_first_root_cof_omega (first : GhFirstRootAt (M:=M) S x β) :
    M.IsCofinality J w β := by
  obtain ⟨U,ju,tu,⟨su,r⟩,_⟩ := first.1
  have wk := gh_native_ready_above_omega Z real seed ju tu su r
  obtain ⟨γ,less,cf,_,root⟩ := gh_nested_root_cofinal Z real dc seed wk first.1
  rcases less with rfl|lt
  · exact cf
  exact (first.2 γ lt root).elim

#print axioms gh_nested_ready
#print axioms gh_nested_fixed_root
#print axioms gh_nested_root_cofinal
#print axioms gh_first_root_cof_omega
end UltimateL.Intro.RankMarker
