import UltimateL_WoodinDerivedODDefinition
import UltimateL_WoodinGHUnionSeedOD

/-! Push native OD and HOD through the inclusion of a real-set seed model. This asserts inclusion and does not assert elementarity of the HOD map. -/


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

variable (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)

theorem gh_union_od_congr (same : ∀ z, La_d S z ↔ La_d T z)
    (u : (relativeModel Z S).Domain) (od : Od_d (M:=relativeModel Z S) u) :
    Od_d (M:=relativeModel Z T) ⟨u.val,(same _).mp u.property⟩ := by
  let L := relativeModel Z S
  let D := relativeModel Z T
  let j : L.Domain → D.Domain := fun a => ⟨a.val,(same _).mp a.property⟩
  have onto : Function.Surjective j := fun b => ⟨⟨b.val,(same _).mpr b.property⟩,rfl⟩
  have mem (a b : L.Domain) : L.mem a b ↔ D.mem (j a) (j b) := Iff.rfl
  let ρ : Env L 1 := ⟨fun _ => u,fun _ => u⟩
  have iso := formula_image_l j onto mem (od_m .newest) ρ
  exact (od_sat_l (image_env_l j ρ) .newest).mp (iso.mp ((od_sat_l ρ .newest).mpr od))

include real ad seed ar in
set_option maxHeartbeats 950000 in
theorem gh_union_seed_od_up (rw : RankedWadge (D:=M) w R Q α G)
    (u : (relativeModel Z S).Domain) (od : Od_d (M:=relativeModel Z S) u) :
    Od_d (M:=M) u.val := by
  obtain ⟨T,tr,ot,same⟩ := gh_union_native_od_parameter Z real ad seed ar rw
  exact ambient_od_of_native_od_of_od_seed Z tr ot ⟨u.val,(same _).mp u.property⟩
    (gh_union_od_congr Z same u od)

include real ad seed ar in
theorem gh_union_seed_hod_up (rw : RankedWadge (D:=M) w R Q α G)
    (u : (relativeModel Z S).Domain) (hod : Hod_d (M:=relativeModel Z S) u) :
    Hod_d (M:=M) u.val := by
  let e := la_inner_l Z seed.transitive
  obtain ⟨Y,tr,uy,all⟩ := hod
  refine ⟨Y.val,?_,uy,?_⟩
  · intro a ay b ba
    obtain ⟨x,xy,rfl⟩ := (e.full Y a).mp ay
    obtain ⟨z,zx,rfl⟩ := (e.full x b).mp ba
    exact tr x xy z zx
  intro a ay
  obtain ⟨x,xy,rfl⟩ := (e.full Y a).mp ay
  exact gh_union_seed_od_up Z real ad seed ar rw x (all x xy)

include seed ar in
theorem gh_union_hod_inclusion (gap : GhIndexedGap Z w R θ I x f g) :
    let W := la_model_zf_l S Z seed.transitive
    ∃ e : FullMap (hod_model_l W) (hod_model_l Z), Im_d e.map ∧
      ∀ u, (e.map u).val = u.val.val := by
  let W := la_model_zf_l S Z seed.transitive
  let L := hod_model_l W
  let H := hod_model_l Z
  let i := la_inner_l Z seed.transitive
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima Z gap.real
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) pow
    (gh_wadge_minimal_of_degree_minimum Z gap.real gap.finite pow gap.minimum)
  let j : L.Domain → H.Domain := fun a => ⟨a.val.val,
    gh_union_seed_hod_up Z gap.real gap.ad seed ar rw a.val a.property⟩
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H.Domain => z.val) h))
  have full : ∀ a b, H.mem b (j a) ↔ ∃ c, L.mem c a ∧ j c = b := by
    intro a b
    constructor
    · intro ba
      obtain ⟨c,ca,cb⟩ := (i.full a.val b.val).mp ba
      exact ⟨⟨c,hod_transitive_l a.property ca⟩,ca,Subtype.ext cb⟩
    rintro ⟨c,ca,rfl⟩
    exact ca
  refine ⟨⟨j,inj,full⟩,⟨inj,full,?_⟩,fun _ => rfl⟩
  intro a oa
  let h := ghHodIncl Z
  have ob := (@KP.kp_ord_image_l _ _ (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z))) K
    h.map h.inj h.full a).mp oa
  obtain ⟨b,eq⟩ := i.ord a.val ob
  have ord := (@KP.kp_ord_image_l _ _ (ZF.modelsKP W) K Subtype.val i.inj i.full b).mpr
    (eq.symm ▸ ob)
  exact ⟨⟨b,hod_ordinal_l W ord⟩,Subtype.ext eq⟩

#print axioms gh_union_od_congr
#print axioms gh_union_seed_od_up
#print axioms gh_union_seed_hod_up
#print axioms gh_union_hod_inclusion
end UltimateL.Intro.RankMarker
