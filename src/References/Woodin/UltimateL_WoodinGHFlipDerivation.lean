import UltimateL_WoodinGHLocalFlip

/-! The two support ordinals are chosen before the input table.
The same bounded formula computes each output row for the whole
family, using only restrictions of its index. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse

set_predicate GhPoolCover / ghPoolCover_m (R D) in M using J, Z.1 :=
  ⟪∃ G, Formula.satisfies_isFunction_iff(G) ∧
    ∀ U ∈ D, ∃ z ∈ R, rd_entry0_sat_l(z,U,G)⟫

set_predicate GhUses / ghUses_m (F D) in M :=
  ⟪∀ s U, rd_entry0_sat_l(s,U,F) → U ∈ D⟫

set_predicate GhAgrees / ghAgrees_m (s F G) in M :=
  ⟪∀ v V, v ⊆ s → (rd_entry0_sat_l(v,V,F) ↔ rd_entry0_sat_l(v,V,G))⟫

set_option maxHeartbeats 2000000 in
set_predicate GhFlipFamily / ghFlipFamily_m (w θ P I D) in M using Z, Z.1, J :=
  ⟪∃ κ ∈ θ, ∃ p ∈ θ, ∃ Q H, Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧
    fseq_space_sat_l(w,Q,H) ∧
    (∀ F, GhUses(F,D) → GhPresentation(w,P,I,F) → ∃ A, GhLocalOutput(w,P,I,Q,H,κ,F,p,A)) ∧
    ∀ F A G B s, GhLocalOutput(w,P,I,Q,H,κ,F,p,A) → GhLocalOutput(w,P,I,Q,H,κ,G,p,B) →
      GhAgrees(s,F,G) → GhAgrees(s,A,B)⟫

include Z in
theorem gh_flip_family {w R θ P I D : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pt : M.mem P θ) (index : Fseq_space_d J w w I) (cover : GhPoolCover Z R D) :
    GhFlipFamily Z w θ P I D := by
  obtain ⟨G,gf,onto⟩ := cover
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have pk := ok.transitive ν vk P pv
  obtain ⟨p,small,alpha⟩ := gh_pool_alphabet Z real th ad dc pt wk kt gf onto
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  refine ⟨κ,kt,p,small,Q,H,pair,space,?_,?_⟩
  · intro F range pres
    exact gh_local_flip Z real.1 dc wk reg weak (th.1.mem pt) pk index pair space pres
      (alpha F range pres.2.1)
  · intro F A F' B s a b eq v U vs
    exact (a.2.1 v U).trans ((and_congr Iff.rfl
      (gh_local_congr (fun t V tv => eq t V fun i hi => vs i (tv i hi)))).trans (b.2.1 v U).symm)

set_option maxHeartbeats 2700000 in
set_predicate GhFlipClosure / ghFlipClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ I D, fseq_space_sat_l(w,w,I) → GhPoolCover(R,D) → GhFlipFamily(w,θ,P,I,D)⟫

noncomputable def ghFlipClosureSentence : Sentence :=
  Sentence.ofFormula ghFlipClosure_m ghFlipClosure_m_freeClosed

set_option maxHeartbeats 1600000 in
theorem gh_flip_derivation : Derives ZFAD ghFlipClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghFlipClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt I Y index cover
  exact gh_flip_family D real ad dc th pt index cover

#print axioms gh_flip_family
#print axioms gh_flip_derivation
end UltimateL.Intro.RankMarker
