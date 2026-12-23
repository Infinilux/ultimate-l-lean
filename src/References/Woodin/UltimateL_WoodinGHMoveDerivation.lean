import UltimateL_WoodinGHMoveUnique
import UltimateL_WoodinGHShortDerivation

/-! The object-language uniqueness theorem uses only ZF. Both
assignment sets and both evaluation tables are local to their carriers. -/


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

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable {e c' m' x' α' β' X' E' a' s' t' p' z' : M.Domain}

set_option maxHeartbeats 3200000 in
set_predicate GhMoveDomain / ghMoveDomain_m (B q X) in M using K, Z.1, J :=
  ⟪X ∈ B ∧ ∃ α z p t, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ GhCutRankAt(B,α,X)⟫

theorem gh_move_domain (tb : M.TransitiveSet B) (h : GhCutFrame Z B w q x α X D) :
    GhMoveDomain Z B q Y ↔ Y = X := by
  obtain ⟨_,_,_,_,_,_,_,_,xb,_,_,_,l,k,rank,_⟩ := h
  have pa := gh_pair_cert_ambient Z l
  have pb := gh_pair_cert_ambient Z k
  constructor
  · rintro ⟨yb,b,_,_,t,h',k',V,vb,F,fb,read⟩
    obtain rfl := (oc_pair_injective_l J Z pb k').1
    obtain rfl := (oc_pair_injective_l J Z pa h').1
    exact (rank.unique_l Z tb xb yb ⟨V,F,vb,fb,read⟩).symm
  rintro rfl
  obtain ⟨V,F,vb,fb,read⟩ := rank
  exact ⟨xb,_,_,_,_,pa,pb,V,vb,F,fb,read⟩

set_option maxHeartbeats 3800000 in
set_predicate GhMoveRigidity / ghMoveRigidity_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C q X x y, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    Formula.satisfies_isTransitive_iff(C) → rd_closed_sat_l(B) → rd_closed_sat_l(C) →
    w ∈ B → w ∈ C → GhCutDecodes(B,q,x) → GhCutDecodes(C,q,y) →
    GhMoveDomain(B,q,X) → GhMoveDomain(C,q,X) → x = y⟫

noncomputable def ghMoveRigiditySentence : Sentence :=
  Sentence.ofFormula ghMoveRigidity_m ghMoveRigidity_m_freeClosed

set_option maxHeartbeats 3600000 in
theorem gh_move_rigidity_derivation : Derives ZF ghMoveRigiditySentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghMoveRigidity_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w B C q X x y hw tb tc rb rc wb wc one two left right
  obtain ⟨α,U,D,h⟩ := (gh_cut_frames W tb rb hw wb).mp ((gh_cut_decodes tb).mp one)
  obtain ⟨β,T,E,g⟩ := (gh_cut_frames W tc rc hw wc).mp ((gh_cut_decodes tc).mp two)
  obtain rfl := (gh_move_domain W tb h).mp left
  obtain rfl := (gh_move_domain W tc g).mp right
  obtain rfl := gh_move_unique W hw tb rb tc rc h g
  exact fun _ => Iff.rfl

#print axioms gh_move_domain
#print axioms gh_move_rigidity_derivation
end UltimateL.Intro.RankMarker
