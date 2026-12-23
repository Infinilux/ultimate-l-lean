import UltimateL_WoodinGHUnionManyOrigin
import UltimateL_WoodinGHUnionSeedHOD
import UltimateL_WoodinGHUnionSeedCut

/-! A single countable set in HOD covers the OD reals of every real-set seed whose relative Theta is bounded by the SCS height. -/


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

local_alias "H₁" => hod_model_l Z
local_alias "W₁" => ZFC.models_zf_l (hod_zfc Z)
variable (d₁ : RankCut W₁)

variable (gap : GhIndexedGap Z w R θ I x f g)
    (many : GhUnionManyGaps Z w R θ I f g)
    (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
    (card : M.IsCardinal J δ)

include gap in
theorem gh_union_point_excludes_small_seed (br : M.MemberSubset B R)
    (s : Seed (M:=M) B R S)
    (small : ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y) :
    ¬ ∃ y : (relativeModel Z S).Domain, y.val = x ∧ Od_d (M:=relativeModel Z S) y := by
  intro od
  obtain ⟨Y,T,yr,t,all⟩ := gap.generator
  obtain ⟨A,L,point⟩ := gh_principal_point_of_od Z gap.real gap.dc gap.theta yr t all
    gap.finite gap.minimum gap.xr gap.od
  have red := (point.2.2.2 B S br s).2.1.mpr ((point.2.2.2 B S br s).2.2.2.mpr od)
  obtain ⟨E,er,es,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point br s red
  exact np (gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta (small E er es)).1

def GhUnionSeedSample (R δ : M.Domain) (r D : H₁.Domain) : Prop :=
  ∀ B S, M.MemberSubset B R → ∀ s : Seed (M:=M) B R S, ∀ β, ThetaAt Z s β →
    M.MemberSubset β δ → ∀ z : H₁.Domain, H₁.mem z r →
    (∃ y : (relativeModel Z S).Domain, y.val = z.val ∧ Od_d (M:=relativeModel Z S) y) →
    H₁.mem z D

include many un height card in
set_option maxHeartbeats 2000000 in
theorem gh_union_count_seed_ods :
    ∃ v r D : H₁.Domain, v.val = w ∧ Baire_d (kp_pair_l (ZF.modelsKP W₁)) v r ∧
      H₁.MemberSubset D r ∧ H₁.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W₁)) D v ∧
      GhUnionSeedSample Z R δ r D := by
  obtain ⟨v,r,D,eq,lo,dr,small,miss⟩ := many
  refine ⟨v,r,D,eq,lo,dr,small,?_⟩
  intro B S br seed β bound le z zr od
  apply Classical.byContradiction
  intro no
  have bad := miss z zr no
  exact gh_union_point_excludes_small_seed Z bad br seed
    ((gh_union_seed_theta_iff Z bad.real bad.idx bad.ad bad.dc bad.theta un height card seed bound).mp le) od

include gap in
set_option maxHeartbeats 1700000 in
theorem gh_union_sample_inner_reals {r D v : H₁.Domain}
    (hv : Baire_d (kp_pair_l (ZF.modelsKP W₁)) v r)
    (sample : GhUnionSeedSample Z R δ r D) (br : M.MemberSubset B R)
    (s : Seed (M:=M) B R S) (bound : ThetaAt Z s β) (le : M.MemberSubset β δ) :
    let W := la_model_zf_l S Z s.transitive
    let L := hod_model_l W
    let E := ZFC.models_zf_l (hod_zfc W)
    ∃ e : FullMap L H₁, Im_d e.map ∧ (∀ a, (e.map a).val = a.val.val) ∧
      ∀ b p, Baire_d (kp_pair_l (ZF.modelsKP E)) b p →
        ∀ z, L.mem z p → H₁.mem (e.map z) D := by
  let W := la_model_zf_l S Z s.transitive
  let E := ZFC.models_zf_l (hod_zfc W)
  obtain ⟨e,inner,im⟩ := gh_union_hod_inclusion Z s br gap
  refine ⟨e,inner,im,?_⟩
  intro b p low z zp
  exact sample B S br s β bound le (e.map z) (real_image W₁ e.inj e.full E low hv zp)
    ⟨z.val,(im z).symm,hod_od_l z.property⟩

#print axioms gh_union_point_excludes_small_seed
#print axioms gh_union_count_seed_ods
#print axioms gh_union_sample_inner_reals
end UltimateL.Intro.RankMarker
