import UltimateL_WoodinGHFlatTotalCarrier
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G : M.Domain}

/- A genuine uncountable Jensen stage. Only the length ω₁ union
closure is used, and no presentation of a global truth relation,
or simultaneous choice of charts for the smaller stages, is required. -/
include real ad dc th idx in
set_option maxHeartbeats 1900000 in
theorem gh_native_jensen_omega_one
    (hΩ : M.IsHartogsNumber J Ω w) (union : GhUnionClosed Z w R θ Ω)
    (base : GhNativeCarrier Z w R θ f g S)
    (level : Ja_d (M:=M) S Ω C) :
    GhNativeCarrier Z w R θ f g C := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨z,ez,zo,zero⟩ := gh_native_jensen_zero_idx Z (S:=S) (co_hartogs_omega_limit_l K real.1 hΩ)
  have nz : Num_d 0 z := ez
  have zw := num_mem_l Z.1 real.1 nz
  obtain ⟨E,P,F,pres,wc,rd,ed,lit⟩ := base
  have start : GhNativeAt Z w R θ f g S F := by
    refine ⟨E,P,pres,wc,?_,ed,fun x xr q eq => lit x q xr eq⟩
    intro a b
    exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  have sc := Relative.ja_mono_l S zk (hΩ.1.transitive z zo) zero.2 level.2
  have tr := Relative.ja_transitive_l S zk wc.transitive level.2
  obtain ⟨D,table⟩ := gh_flat_table_exists Z w R z f g S F Ω C
  have fn := gh_flat_table_functional Z real idx ez zw (fn0_function_l K wc.function) table
  have onto := gh_flat_genuine_range Z real idx zw hΩ level wc.onto table
  have pc : GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g S F Ω C) := by
    intro p q pn qn
    exact gh_flat_unbounded_comparison Z real ad dc th idx hΩ level ez zw zero start union pn qn
  obtain ⟨valid,edge⟩ := gh_flat_separate_comparison Z real ad dc th table fn @pc
  have bound p x (px : Rd_entry_d p x D) : M.mem p R ∧ M.mem x C :=
    ⟨((table _ _).mp px).1,((table _ _).mp px).2.1⟩
  have mark x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) : Rd_entry_d a x D := by
    have ar := (real.2 _).mpr (fn0_function_l K xa.1)
    have ax := lit x a xr xa
    exact gh_flat_table_closed table a ar x (sc _ (wc.function.bound_l ax).2)
      ⟨z,zw,a,ar,gh_omega_route_literal Z real idx xr xa,.inl ⟨nz,ax⟩⟩
  exact gh_flat_total_carrier Z real ad dc th idx tr bound fn onto mark valid @edge

include real ad dc th idx in
theorem gh_presented_jensen_omega_one
    (hΩ : M.IsHartogsNumber J Ω w) (union : GhUnionClosed Z w R θ Ω)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (pA : GhPresented Z w R θ A)
    (level : Ja_d (M:=M) S Ω C) :
    GhNativeCarrier Z w R θ f g C := by
  obtain ⟨_,_,_,_,base⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed pA
  exact gh_native_jensen_omega_one Z real ad dc th idx hΩ union base level

include real ad dc th idx in
theorem gh_omega_one_original_root_decoder {x : M.Domain}
    (hΩ : M.IsHartogsNumber J Ω w) (union : GhUnionClosed Z w R θ Ω)
    (xr : M.mem x R) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (pA : GhPresented Z w R θ A) (ot : M.mem Ω θ)
    (level : Ja_d (M:=M) S Ω C) (st : M.mem S C)
    (ready : GhReadyAt (M:=M) S C st) (root : GhNativeRootDecoder (M:=M) C x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) :=
  gh_native_relative_jensen_step_original_decoder Z real ad dc th idx xr ar seed ot level
    (gh_presented_jensen_omega_one Z real ad dc th idx hΩ union ar seed pA level) st ready root

#print axioms gh_native_jensen_omega_one
#print axioms gh_presented_jensen_omega_one
#print axioms gh_omega_one_original_root_decoder
end UltimateL.Intro.RankMarker
