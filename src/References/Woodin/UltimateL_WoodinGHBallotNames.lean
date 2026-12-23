import UltimateL_WoodinGHCriticalCompetition
import UltimateL_WoodinGHConeOD
import UltimateL_WoodinGHOrdinalUnionBase
import UltimateL_WoodinGHHcTruthBuild

/-! A real code specifies a unique transitive HC support. Invalid codes need no value. -/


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

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)

def GhBallotNames (R H L : M.Domain) : Prop :=
  M.IsSetFunction J L ∧
    (∀ b T, Rd_entry_d b T L → M.mem T H ∧ M.TransitiveSet T) ∧
    ∀ a, M.mem a H → ∃ b T, M.mem b R ∧ Rd_entry_d b T L ∧ M.mem a T

include real hc in
set_option maxHeartbeats 3300000 in
theorem gh_ballot_names : ∃ L, GhBallotNames Z R H L := by
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have incl b (bf : Fn0_d w w b) : M.mem b R := (real.2 b).mpr (fn0_function_l K bf)
  obtainₛ X,cup := ⟪R ∪ H⟫
  obtainₛ L,rel,read := ⟪b,T ∈ X | b ∈ R ∧ T ∈ H ∧
    ∃ x D Y F, Kc_iso_d(w,z,f,g,b,D,Y,F,x) ∧ tc_sat_l(x,T)⟫ using J
  refine ⟨L,⟨rel.1,?_⟩,?_,?_⟩
  · intro b S T bs bt
    obtain ⟨_,_,_,_,x,_,_,_,u,xs⟩ := (read b S).mp bs
    obtain ⟨_,_,_,_,y,_,_,_,v,yt⟩ := (read b T).mp bt
    have eq := (kc_eq_truth_l (A:=R) Z real.1 idx hz zw incl u v).mp
      ((kc_eq_truth_l (A:=R) Z real.1 idx hz zw incl u u).mpr rfl)
    subst y
    exact tc_unique_l Z.1 xs yt
  · intro b T bt
    obtain ⟨_,_,_,th,_,_,_,_,_,tc⟩ := (read b T).mp bt
    exact ⟨th,tc.1⟩
  intro a ah
  obtain ⟨b,D,Y,F,br,iso,_⟩ := gh_hc_one_name Z real idx zw ((hc a).mp ah)
  obtain ⟨T,tc⟩ := ZF.tc_exists_l J Z a
  obtain ⟨V,tv,sv,av,_⟩ := gh_hull_support Z real.1 ((hc a).mp ah) ((hc a).mp ah)
  have th := (hc T).mpr (gh_counted_subset Z real.1 tv sv (tc.2.2 V tv av))
  exact ⟨b,T,br,(read b T).mpr ⟨(cup b).mpr (.inl br),(cup T).mpr (.inr th),
    br,th,a,D,Y,F,iso,tc⟩,tc.2.1⟩

#print axioms gh_ballot_names
end UltimateL.Intro.RankMarker
