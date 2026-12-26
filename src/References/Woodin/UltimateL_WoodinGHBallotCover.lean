import UltimateL_WoodinGHBallotNames

/-! Uniform transitive covers for all codes in a countable Martin sample. -/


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

variable (names : GhBallotNames Z R H L)

set_predicate GhBallotCover / ghBallotCover_m (H L S V) in M using Z.1, J :=
  ⟪∀ a, a ∈ V ↔ a ∈ H ∧ ∃ b ∈ S, ∃ T, rd_entry0_sat_l(b,T,L) ∧ a ∈ T⟫

include Z in
theorem gh_ballot_unique (left : GhBallotCover (M:=M) H L S V)
    (right : GhBallotCover (M:=M) H L S W) : V = W :=
  Z.1.eq_of_same_members V W (fun a => (left a).trans (right a).symm)

include hc names in
theorem gh_ballot_transitive (cover : GhBallotCover (M:=M) H L S V) : M.TransitiveSet V := by
  intro a av b ba
  obtain ⟨ah,c,cs,T,ct,at'⟩ := (cover a).mp av
  exact (cover b).mpr ⟨gh_hc_space_transitive hc a ah b ba,c,cs,T,ct,(names.2.1 c T ct).2 a at' b ba⟩

include hw dc hc names in
set_option maxHeartbeats 2800000 in
theorem gh_ballot_cover (small : ∃ g, Fn0_d w S g ∧ M.IsSetSurjectiveOnto J g w S) :
    ∃ V, M.mem V H ∧ GhBallotCover (M:=M) H L S V := by
  obtain ⟨g,fg,onto⟩ := small
  obtainₛ V,read := ⟪a ∈ H | ∃ b ∈ S, ∃ T, rd_entry0_sat_l(b,T,L) ∧ a ∈ T⟫
  have tv := gh_ballot_transitive Z hc names (S:=S) (V:=V) read
  obtainₛ X,cup := ⟪w ∪ H⟫
  obtainₛ G,rel,law := ⟪i,T ∈ X | ∃ b ∈ S, rd_entry0_sat_l(i,b,g) ∧ rd_entry0_sat_l(b,T,L)⟫ using J
  have fn : M.IsSetFunction J G := by
    refine ⟨rel.1,?_⟩
    intro i T U it iu
    obtain ⟨_,_,b,_,ib,bt⟩ := (law i T).mp it
    obtain ⟨_,_,c,_,ic,cu⟩ := (law i U).mp iu
    obtain rfl := (fn0_function_l K fg).1.2 i b c ib ic
    exact names.1.2 b T U bt cu
  obtainₛ idw,ident := ⟪idₛ(w)⟫ using J
  refine ⟨V,(hc V).mpr (gh_counted_subset Z hw tv ?_ (fun _ => id)),read⟩
  apply gh_dc_countable_indexed_union Z hw dc ⟨idw,ident.1⟩ fn
  · intro i T _ it
    obtain ⟨_,_,b,_,_,bt⟩ := (law i T).mp it
    exact gh_thin_small Z hw ((hc T).mp (names.2.1 b T bt).1)
  intro a
  constructor
  · intro av
    obtain ⟨_,b,bs,T,bt,at'⟩ := (read a).mp av
    obtain ⟨i,iw,ib⟩ := onto b bs
    exact ⟨i,T,iw,(law i T).mpr ⟨(cup i).mpr (.inl iw),
      (cup T).mpr (.inr (names.2.1 b T bt).1),b,bs,ib,bt⟩,at'⟩
  rintro ⟨i,T,_,it,at'⟩
  obtain ⟨_,_,b,bs,_,bt⟩ := (law i T).mp it
  exact (read a).mpr ⟨gh_hc_space_transitive hc T (names.2.1 b T bt).1 a at',b,bs,T,bt,at'⟩

#print axioms gh_ballot_unique
#print axioms gh_ballot_transitive
#print axioms gh_ballot_cover
end UltimateL.Intro.RankMarker
