import UltimateL_WoodinGHWilsonPool

/-! Object-language consequences of the countable-pool theorem.
All trees over the displayed alphabet are treated simultaneously. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)
    (plenty : ∀ i W, M.mem i w → GhPoolEntry (M := M) w P i W →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r W L)
open UltimateL.Intro.WeakCollapse
variable (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H)

include dc real ad th pt pair space in
theorem gh_wilson_tree (cover : GhMeasureCover Z w R P) (sub : M.MemberSubset A R)
    (tree : Tree_d H T) (test : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x A)) :
    GhPresented Z w R θ A := by
  obtain ⟨E,pool,good⟩ := gh_wilson_pool Z dc real ad th pt pair space cover T
  exact gh_weak_to_strong Z dc real ad th sub ⟨P,pt,Q,H,T,E,pair,space,tree,pool,
    fun x xf => ⟨test x xf,fun xa => good x xf ((test x xf).mpr xa)⟩⟩

set_option maxHeartbeats 3000000 in
set_predicate GhWilsonTree / ghWilsonTree_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, GhMeasureCover(w,R,P) → ∀ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,P) →
      fseq_space_sat_l(w,Q,H) → Tree_d(H,T) →
      ∃ E, GhGoodPool(w,P,Q,H,T,E) ∧ ∀ A, A ⊆ R →
        (∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ A)) →
          GhPresented(w,R,θ,A) ∧ GhRawHom(w,θ,A)⟫

noncomputable def ghWilsonTreeSentence : Sentence :=
  Sentence.ofFormula ghWilsonTree_m ghWilsonTree_m_freeClosed

set_option maxHeartbeats 1800000 in
theorem gh_wilson_tree_derivation : Derives ZFAD ghWilsonTreeSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghWilsonTree_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt cover Q H T pair space tree
  obtain ⟨E,pool⟩ := gh_wilson_pool Z dc real ad th pt pair space cover T
  refine ⟨E,pool,?_⟩
  intro A sub test
  have h := gh_wilson_tree Z dc real ad th pt pair space cover sub tree test
  exact ⟨h,gh_denormalize Z real ad dc th h⟩

#print axioms gh_wilson_tree
#print axioms gh_wilson_tree_derivation
end UltimateL.Intro.RankMarker
