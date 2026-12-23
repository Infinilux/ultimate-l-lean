import UltimateL_WoodinGHShortLocal

/-! Rebuild all of the original ordinal and syntax certificates from the
rank alone. Only the local assignment clause changes. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

def GhShortTape (T w q x : M.Domain) : Prop :=
  ∃ α z p t X e a s, M.mem w T ∧ M.mem x T ∧ M.mem X T ∧ M.mem e T ∧ M.mem a T ∧ M.mem s T ∧
    GhPairCert J T α z t ∧ GhPairCert J T t p q ∧ Vr_d T α X ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem e X ∧ GhSyntaxTape Z T w a z ∧ GhSeqTape Z T w s p ∧
    GhShortLocal Z T w X e a s x

include real wk reg ar seed ju in
set_option maxHeartbeats 2300000 in
theorem gh_short_frame (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) :
    M.mem α κ ∧ M.mem q κ ∧ GhShortTape Z U w q x := by
  obtain ⟨z,p,t,e,a,s,_,_,_,_,_,_,h,k,rank,zero,ex,sc,os,assign,loc,uniq⟩ := h
  obtain ⟨tu,_,_,_,height⟩ := gh_cut_ready Z real wk reg ar seed ju
  have tr := seed.transitive
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨ak,r⟩ := gh_cut_rank_down Z real wk reg ar seed ju ty uy rank xu
  obtain ⟨au,su,eu',xu',low,n,par⟩ := gh_short_local Z real wk reg seed ju ty uy xu zero ex assign loc uniq
  obtain ⟨zk,syntax'⟩ := gh_cut_syntax Z real.1 wk reg tr ju sc
  have small (i v) (iv : Rd_entry_d i v s) : M.mem v κ := by
    obtain ⟨m,_,_,_,_,ord,_⟩ := os
    exact (height v).mpr ⟨tu X xu v (par.output_mem_of_pairMember iv),
      ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv⟩
  obtain ⟨pk,seq⟩ := gh_cut_sequence Z real.1 wk reg tr ju small os
  obtain ⟨tk,h'⟩ := gh_cut_pair Z real.1 wk reg tr ju ak zk (gh_pair_cert_ambient Z h)
  obtain ⟨qk,k'⟩ := gh_cut_pair Z real.1 wk reg tr ju tk pk (gh_pair_cert_ambient Z k)
  exact ⟨ak,qk,α,z,p,t,X,e,a,s,wu,xu',xu,eu',au,su,h',k',r,zero,ex,syntax',seq,low⟩

#print axioms gh_short_frame
end UltimateL.Intro.RankMarker
