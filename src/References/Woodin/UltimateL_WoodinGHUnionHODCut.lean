import UltimateL_WoodinGHUnionRankTransfer
import UltimateL_WoodinGHUnionPrincipalGap

/-! At the original HOD height we obtain precisely the part of the old cut belonging to the smaller HOD. The marked real survives this restriction. -/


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

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

local_alias "H₁" => hod_model_l Z
local_alias "W₁" => ZFC.models_zf_l (hod_zfc Z)
variable (d₁ : RankCut W₁)

include gap point in
set_option maxHeartbeats 4200000 in
theorem gh_union_principal_cut :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z point.2.1.transitive
    let D := ZFC.models_zf_l (hod_zfc W)
    ∃ s : RankCut D, ∃ j : FullMap (s.model D) (d₁.model W₁),
      s.α.val.val = d₁.α.val ∧
      (∀ a, (j.map a).val.val = a.val.val.val) ∧
      ∀ b, (∃ a, j.map a = b) ↔ ∃ y : L.Domain, y.val = b.val.val ∧ Hod_d (M:=L) y := by
  let W := la_model_zf_l S Z point.2.1.transitive
  let D := ZFC.models_zf_l (hod_zfc W)
  obtain ⟨e,inner,img⟩ := gh_union_hod_inclusion Z point.2.1 point.1 gap
  obtain ⟨s,eq,cut⟩ := gh_union_pull_rankcut W₁ D e inner d₁
  obtain ⟨j,comm⟩ := gh_union_rankcut_map W₁ D e s d₁ cut
  have height : s.α.val.val = d₁.α.val := (img s.α).symm.trans (congrArg Subtype.val eq)
  have val a : (j.map a).val.val = a.val.val.val :=
    (congrArg Subtype.val (comm a)).trans (img a.val)
  refine ⟨s,j,height,val,?_⟩
  intro b
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.val,(val a).symm,a.val.property⟩
  rintro ⟨y,hy,hod⟩
  let u : (hod_model_l W).Domain := ⟨y,hod⟩
  have eu : e.map u = b.val := Subtype.ext ((img u).trans hy)
  have us := (cut u).mpr (eu.symm ▸ b.property)
  exact ⟨⟨u,us⟩,Subtype.ext ((comm ⟨u,us⟩).trans eu)⟩

include gap point in
theorem gh_union_od_point_retained :
    ∃ y : (relativeModel Z S).Domain, y.val = x ∧ Hod_d (M:=relativeModel Z S) y := by
  let W := la_model_zf_l S Z point.2.1.transitive
  let r := point.2.1.real Z
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  have named := (point.2.2.2 A S point.1 point.2.1).2.1.mp self
  obtain ⟨y,eq,od⟩ := (point.2.2.2 A S point.1 point.2.1).2.2.2.mp named
  obtain ⟨v,real⟩ := Wadge.reflect_reals Z W (la_inner_l Z point.2.1.transitive) (r:=r) gap.real
  have yr : (relativeModel Z S).mem y r := (show M.mem y.val R from eq.symm ▸ gap.xr)
  exact ⟨y,eq,(hod_iff_od_real W real.1 (fn0_of_function_l (ZF.modelsKP W) ((real.2 _).mp yr))).mpr od⟩

include gap point in
theorem gh_union_marked_cut (b : (d₁.model W₁).Domain) (bx : b.val.val = x) :
    let W := la_model_zf_l S Z point.2.1.transitive
    let D := ZFC.models_zf_l (hod_zfc W)
    ∃ s : RankCut D, ∃ j : FullMap (s.model D) (d₁.model W₁),
      s.α.val.val = d₁.α.val ∧
      (∀ a, (j.map a).val.val = a.val.val.val) ∧
      (∃ a, j.map a = b) ∧
      ∀ u, (∃ a, j.map a = u) ↔
        ∃ y : (relativeModel Z S).Domain, y.val = u.val.val ∧ Hod_d (M:=relativeModel Z S) y := by
  obtain ⟨s,j,eq,comm,law⟩ := gh_union_principal_cut Z gap point d₁
  obtain ⟨y,xy,hod⟩ := gh_union_od_point_retained Z gap point
  exact ⟨s,j,eq,comm,(law b).mpr ⟨y,xy.trans bx.symm,hod⟩,law⟩

#print axioms gh_union_principal_cut
#print axioms gh_union_od_point_retained
#print axioms gh_union_marked_cut
end UltimateL.Intro.RankMarker
