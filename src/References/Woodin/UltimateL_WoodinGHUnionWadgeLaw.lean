import UltimateL_WoodinGHUnionWadgeCut

/-! An object-language cut theorem. The comparison is universal in the ranking. The existence clause states its precise internal minima premise. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

set_option maxHeartbeats 19000000 in
set_predicate GhUnionWadgeLaw / ghUnionWadgeLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∃ δ H, GhUnionHeight(U,δ) ∧ (∀ B, B ∈ H ↔ GhParameterTrees(w,R,B)) ∧
      (∀ Q α G, RankedWadge(w,R,Q,α,G) → ∀ B ρ, rd_entry0_sat_l(B,ρ,G) →
        (B ∈ H ↔ ρ ∈ δ) ∧ (B ∈ U ↔ ρ ∈ δ)) ∧
      (∀ Q, (∀ B, B ∈ Q ↔ B ⊆ R) →
        (∀ S, S ⊆ Q → (∃ A, A ∈ S) → ∃ A ∈ S, ∀ B ∈ S, ¬ WadgeStrict(w,R,B,A)) →
        WadgeOrdinalCut(w,R,δ,H))⟫

noncomputable def ghUnionWadgeSentence : Sentence :=
  Sentence.ofFormula ghUnionWadgeLaw_m ghUnionWadgeLaw_m_freeClosed

set_option maxHeartbeats 9700000 in
theorem gh_union_wadge_derivation : Derives ZFAD ghUnionWadgeSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionWadgeLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨δ,height,_,_,_⟩ := gh_union_height W real idx ad dc th un
  obtain ⟨H,scs⟩ := gh_old_scs_pointclass W real ad dc th
  refine ⟨δ,H,height,scs,?_,?_⟩
  · intro Q α G rw B ρ hb
    have br := (rw.1 _).mp (rw.2.2.1.bound_l hb).1
    exact ⟨(scs B).trans (gh_union_wadge_trees W real idx ad dc th un height rw hb),
      (gh_union_presented_iff W real idx ad dc th un br).trans
        (gh_union_wadge_iff W real idx ad dc th un height rw hb)⟩
  intro Q pow least
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima W real
    (unary_wadge_semilinearity_of_ad W real ad) pow least
  exact gh_union_wadge_class W real idx ad dc th un height rw scs

#print axioms gh_union_wadge_derivation
end UltimateL.Intro.RankMarker
