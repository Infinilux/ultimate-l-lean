import UltimateL_WoodinGHUnionSeedRank
import UltimateL_WoodinGHUnionRealSize

/-! The Wadge length and seed-membership theorem in the original proof kernel. The height in the seed is defined by its actual real surjections. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (rw : RankedWadge (D:=M) w R Q α G)
variable (semi : UnaryWadgeSemilinearity (D:=M) w R)

variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

include real rw semi seed bound in
theorem gh_union_seed_rank_onto (ha : Rd_entry_d A ρ G) (ne : ∃ z, M.mem z ρ) :
    La_d S A ↔ GhUnionSeedOnto Z R S ρ := by
  rw [gh_union_seed_rank_iff Z real rw semi seed bound ha]
  obtain ⟨b,rfl,tb⟩ := bound
  exact (gh_seed_norm_at_iff_internal_theta Z seed (rw.2.1.mem (rw.2.2.1.bound_l ha).2) ne tb).symm

set_option maxHeartbeats 19000000 in
set_predicate GhUnionSeedRankLaw / ghUnionSeedRankLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R Q α G, baire_sat_l(w,R) → RankedWadge(w,R,Q,α,G) →
    Theta(R,α) ∧ ∀ B S, (∃ p, pair_sat_l(p,B,R) ∧ tc_sat_l(p,S)) →
      ∃ β, Formula.satisfies_isOrdinal_iff(β) ∧ (∃ i, i ∈ β) ∧
        ¬ GhUnionSeedOnto(R,S,β) ∧ (∀ i ∈ β, (∃ j, j ∈ i) → GhUnionSeedOnto(R,S,i)) ∧
        ∀ A ρ, rd_entry0_sat_l(A,ρ,G) → (la_sat_l(S,A) ↔ ρ ∈ β)⟫

noncomputable def ghUnionSeedRankSentence : Sentence :=
  Sentence.ofFormula ghUnionSeedRankLaw_m ghUnionSeedRankLaw_m_freeClosed

set_option maxHeartbeats 8800000 in
theorem gh_union_seed_rank_derivation : Derives ZFAD ghUnionSeedRankSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionSeedRankLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  intro w R Q α G real rw
  have semi := unary_wadge_semilinearity_of_ad W real ad
  obtain ⟨θ,ht⟩ := theta_exists W R
  refine ⟨(gh_union_ranked_theta W real ht rw semi).symm ▸ ht,?_⟩
  intro B S seed
  have t : Seed (M:=V) B R S := seed
  obtain ⟨b,tb⟩ := theta_exists (la_model_zf_l S W t.transitive) (t.real W)
  have h : ThetaAt W t b.val := ⟨b,rfl,tb⟩
  have ob := gh_seed_theta_ordinal W t h
  obtain ⟨i,ib⟩ := tb.2.1.1
  have ne : ∃ i, V.mem i b.val := ⟨i.val,ib⟩
  refine ⟨b.val,ob,ne,?_,?_,fun _ _ ha => gh_union_seed_rank_iff W real rw semi t h ha⟩
  · exact fun hit => KP.mem_irrefl_d (ZF.modelsKP W) b.val
      ((gh_seed_norm_at_iff_internal_theta W t ob ne tb).mp hit)
  exact fun i ib ne' => (gh_seed_norm_at_iff_internal_theta W t (ob.mem ib) ne' tb).mpr ib

#print axioms gh_union_seed_rank_onto
#print axioms gh_union_seed_rank_derivation
end UltimateL.Intro.RankMarker
