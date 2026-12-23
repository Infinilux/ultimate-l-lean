import UltimateL_WoodinGHNormInduction
import UltimateL_WoodinGHFirstUnion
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

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- Below the first failed union *every* genuine Jensen stage over a
presented generator has an exact presentation. No bound on cofinality,
external well-foundedness, or standardness of ω is used. This statement
does not say that the original decoder has a root below that cutoff. -/
include real ad dc th idx in
theorem gh_native_jensen_with_local_norm
    (norm : GhLocalNorm Z w R θ κ) (sub : M.MemberSubset β κ)
    (union : GhUnionClosed Z w R θ β)
    (base : GhNativeCarrier Z w R θ f g S)
    (level : Ja_d (M:=M) S β C) :
    GhNativeCarrier Z w R θ f g C := by
  obtain ⟨z,ez,_,zero⟩ := gh_native_jensen_zero_idx Z (S:=S) (gh_theta_limit Z real th)
  have nz : Num_d 0 z := ez
  have zw := num_mem_l Z.1 real.1 nz
  obtain ⟨N,single,names,fib⟩ := gh_local_norm_name_fibers Z real ad dc th norm
  obtain ⟨E,P,F,pres,wc,rd,ed,lit⟩ := base
  have start : GhNativeAt Z w R θ f g S F := by
    refine ⟨E,P,pres,wc,?_,ed,fun x xr q eq => lit x q xr eq⟩
    intro a b
    exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨H,⟨U,top,chart⟩,_⟩ := gh_rank_internal_induction Z real ad dc th idx level.1 ez zw zero start single
    (fun i ib => names _ (sub _ ib)) (fun i ib => fib _ (sub _ ib)) union
  obtain ⟨B,Q,bp,wf,read,edge,marks⟩ := gh_nativeAt_parts Z chart
  obtain rfl := Relative.ja_value_unique_l S (ZF.models_kpi_l Z) top level.2
  exact ⟨B,Q,H,bp,wf,read,edge,marks⟩

variable (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (pA : GhPresented Z w R θ A)

include real ad dc th idx ok small bad ar seed pA in
theorem gh_presented_jensen_below_first_exit
    (bk : M.mem β κ) (level : Ja_d (M:=M) S β C) :
    GhNativeCarrier Z w R θ f g C := by
  obtain ⟨_,_,norm,_⟩ := gh_exit_package Z real ad dc th ok small bad
  obtain ⟨_,_,_,_,base⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed pA
  exact gh_native_jensen_with_local_norm Z real ad dc th idx norm (ok.transitive _ bk)
    (small β bk) base level

include real ad dc th idx ok small bad ar seed pA in
theorem gh_original_decoder_below_first_exit
    (xr : M.mem x R) (bk : M.mem β κ) (level : Ja_d (M:=M) S β C) (st : M.mem S C)
    (ready : GhReadyAt (M:=M) S C st) (root : GhNativeRootDecoder (M:=M) C x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨_,kt,_⟩ := gh_exit_package Z real ad dc th ok small bad
  exact gh_native_relative_jensen_step_original_decoder Z real ad dc th idx xr ar seed
    (th.1.transitive _ kt _ bk) level
    (gh_presented_jensen_below_first_exit Z real ad dc th idx ok small bad ar seed pA bk level) st ready root

include real ad dc th idx ok small bad ar seed pA in
theorem gh_original_decoder_or_least_root_above_exit
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) ∨
      ∃ β T, M.MemberSubset κ β ∧ M.mem β θ ∧ Ja_d (M:=M) S β T ∧
        M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
        GhNativeRootDecoder (M:=M) T x decode ∧
        (∀ γ Q, M.mem γ β → Ja_d (M:=M) S γ Q → M.TransitiveSet Q →
          (∃ sq : M.mem S Q, GhReadyAt (M:=M) S Q sq) → ¬ GhNativeRootDecoder (M:=M) Q x decode) := by
  obtain ⟨b,Q,bt,lev,tr,⟨st,ready⟩,root,_,min⟩ := gh_least_original_root_layer Z real idx th ar seed all xr od
  by_cases bk : M.mem b κ
  · exact .inl (gh_original_decoder_below_first_exit Z real ad dc th idx ok small bad ar seed pA
      xr bk lev st ready root)
  · have sub : M.MemberSubset κ b := by
      rcases KP.ordinal_trichotomy_l K ok lev.1 with rfl|lt|gt
      · exact fun _ => id
      · exact lev.1.transitive _ lt
      · exact (bk gt).elim
    exact .inr ⟨b,Q,sub,bt,lev,tr,⟨st,ready⟩,root,min⟩

#print axioms gh_native_jensen_with_local_norm
#print axioms gh_presented_jensen_below_first_exit
#print axioms gh_original_decoder_below_first_exit
#print axioms gh_original_decoder_or_least_root_above_exit
end UltimateL.Intro.RankMarker
