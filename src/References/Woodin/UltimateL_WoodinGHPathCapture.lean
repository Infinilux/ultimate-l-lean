import UltimateL_WoodinGHPathPool

/-! Countable sections at arbitrary countable ordinal parameters
consist of OD reals. The parameter need not be countable in HOD.
Restrict the ranks to a countable bound above the parameter and
ignore sections whose size is not countable. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

include real ad dc ez zw in
set_option maxHeartbeats 2200000 in
theorem gh_path_capture (xr : M.mem x R) (oq : M.IsOrdinal q)
    (qh : Kh_counted_d w q) (test : Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i))
    (small : GhPathSmall Z ψ w R z q) : Od_d x := by
  obtain ⟨Ω,hart⟩ := ZF.exists_hartogsNumber Z J w
  have qq := (hart.2 _ oq).mpr (gh_thin_small Z real.1 qh)
  obtain ⟨δ,dω,qd⟩ := (co_hartogs_omega_limit_l K real.1 hart).2.2 q qq
  have ord := hart.1.mem dω
  have narrow := (hart.2 _ ord).mp dω
  have count (c) (cd : M.mem c δ) : Kh_counted_d w c :=
    gh_counted_subset Z real.1 ord.transitive narrow (ord.transitive.memberSubset cd)
  have each (c) (cd : M.mem c δ) : ∃ A, M.CardinalLessOrEqual J A w ∧
      ∀ y, GhThinRead (M:=M) (ghPathFilter ψ) w R z c y → M.mem y A := by
    by_cases yes : GhPathSmall Z ψ w R z c
    · obtain ⟨B,sb,read⟩ := yes
      exact ⟨B,sb,fun y h => (read y).mpr ⟨h.1,
        ((gh_path_filter Z real ψ h.1 (count c cd)).mp h.2).1⟩⟩
    exact ⟨δ,narrow,fun y h =>
      (yes ((gh_path_filter Z real ψ h.1 (count c cd)).mp h.2).2.2).elim⟩
  obtain ⟨D,sz,cover⟩ := gh_path_pool Z real dc (ghPathFilter ψ) narrow each
  refine gh_path_sections Z real ad dc ez zw (ghPathFilter ψ) ord narrow ?_ sz cover xr qd qh
    ((gh_path_filter Z real ψ xr qh).mpr ⟨test,oq,small⟩)
  exact fun _ _ yr ch hit => ((gh_path_filter Z real ψ yr ch).mp hit).2.1

include real ad dc ez in
theorem gh_path_ordinal_capture (xr : M.mem x R) (oq : M.IsOrdinal q)
    (cq : M.CardinalLessOrEqual J q w)
    (test : Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i))
    {D : M.Domain} (small : M.CardinalLessOrEqual J D w)
    (cover : ∀ y, GhThinRead (M:=M) ψ w R z q y → M.mem y D) : Od_d x := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  have eq : z = o := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun h => (ez _ h).elim,fun h => (empty _ h).elim⟩
  subst o
  have qh := gh_counted_subset Z real.1 oq.transitive cq (show M.MemberSubset q q from fun _ => id)
  obtain ⟨A,read⟩ := gh_thin_set Z ψ (w:=w) (r:=R) (e:=z) (c:=q)
  have sub : M.MemberSubset A D := fun y h => cover y ((read y).mp h)
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J sub
  obtain ⟨_,cnt⟩ := small
  exact gh_path_capture Z real ad dc ez ow ψ xr oq qh test
    ⟨A,ZF.exists_compositionInjection Z J inc cnt,read⟩

#print axioms gh_path_capture
#print axioms gh_path_ordinal_capture
end UltimateL.Intro.RankMarker
