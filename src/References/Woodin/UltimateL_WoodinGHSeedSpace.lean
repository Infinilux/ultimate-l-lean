import UltimateL_WoodinGHSeedPowerLaw
import UltimateL_WoodinGHHoldRivalUniform

/-! A map sends the whole relative assignment space to the next such space,
including the functions that are not images of individual old functions. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map tt in
set_option maxHeartbeats 2400000 in
theorem gh_seed_space (ww : Rd_entry_d w w f) (uv : Rd_entry_d U V f)
    (ds : GhRelativeAssignments Z C w U D) (es : GhRelativeAssignments Z T w V E) :
    Rd_entry_d D E f := by
  obtain ⟨c,R,c',S,mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨D',dt,dd⟩ := emb.1.1.2.2 D ds.1
  let ψ : Formula 1 4 := .iff (.mem .newest (.bound 1)) (fn0_m (.bound 2) (.bound 3) .newest)
  have law := emb.forall_delta_l Z hw map.1 tt mc mt ψ
    (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (.iff (.mem ..) (fn0_delta_l ..))
    ⟨Fin.cases D (Fin.cases w (fun _ => U)),fun _ => w⟩
    ⟨Fin.cases D' (Fin.cases w (fun _ => V)),fun _ => w⟩
    (Fin.cases dd (Fin.cases ww (fun _ => uv)))
  simp only [ψ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1] at law
  have old : ∀ g, M.mem g C → (M.mem g D ↔ Fn0_d w U g) :=
    fun g gc => (ds.2 g gc).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have ds' : GhRelativeAssignments Z T w V D' := ⟨dt,fun g gt =>
    (law.mp old g gt).trans ⟨fn0_function_l K,fn0_of_function_l K⟩⟩
  exact gh_hold_assignments_unique Z tt ds' es ▸ dd

set_option maxHeartbeats 5600000 in
set_predicate GhSeedCertified / ghSeedCertified_m (w C f p s H) in M using Z, Z.1, J :=
  ⟪GhSeedPoint(C,f,p,s,H) ∧ (∃ X, FilterZF.source_sat_l(C,p,X) ∧ rel_ultra_sat_l(p,X,H)) ∧
    GhSeedComplete(C,w,p,H) ∧ GhSeedPower(C,p,H) ∧ ¬ FilterZF.Cc_d(w,p,H)⟫

include hw map rc tt in
theorem gh_seed_certified (tb : M.TransitiveSet B) (wb : M.mem w B)
    (pp : Rd_entry_d p p' f) (sp : M.mem s p') (out : ∀ a, M.mem a p → ¬ Rd_entry_d a s f) :
    ∃ H, GhSeedCertified Z w C f p s H := by
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨H,pt⟩ := gh_seed_of_new Z (emb.1.1.input_mem_of_pairMember pp) pp sp
    (fun a _ ar => out a ((emb.member_l J Z hw mc mt ar pp).mpr sp) ar)
  exact ⟨H,pt,gh_seed_ultra Z hw map rc tt pt,
    fun _ gc fn => gh_seed_sequence Z hw map rc tt pt (map.2.2.2.1 w wb)
      (fun i iw => map.2.2.2.1 i (tb w wb i iw)) gc fn,
    gh_seed_realize Z hw map rc tt pt,gh_seed_not_cc Z hw map rc tt pt⟩

#print axioms gh_seed_space
#print axioms gh_seed_certified
end UltimateL.Intro.RankMarker
