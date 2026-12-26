import UltimateL_WoodinGHUnionRelations

/-! Translate application of an arbitrary named binary relation into three binary tests and one existential real. Both projections and the subset test refer to the same ordinal name map. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

include Z in
set_option maxHeartbeats 3000000 in
theorem gh_union_coordinate_tests (py : M.IsPowerSetOf Y W) (inj : M.IsSetInjectionFromTo J I W κ)
    (gf : M.IsSetFunctionFromTo J G R κ) (go : M.IsSetSurjectiveOnto J G R κ)
    (lf : M.IsSetFunctionFromTo J L R X) (hf : M.IsSetFunctionFromTo J H R Y)
    (read : ∀ p E A t k, Rd_entry_d p E H → Rd_entry_d p A L → Rd_entry_d t k I →
        (M.mem t E ↔ M.mem k A)) :
    ∃ C D, ∀ p x y, M.mem p R → M.mem x R → M.mem y R →
      (GhUnionRel (M:=M) G H p x y ↔ ∃ z, M.mem z R ∧ GhUnionEval (M:=M) G L p z ∧
        GhUnionCoord (M:=M) G C z x ∧ GhUnionCoord (M:=M) G D z y) := by
  obtainₛ C,_c,left := ⟪k,i ∈ κ | ∃ t ∈ W, ∃ j ∈ κ,
    rd_entry0_sat_l(t,k,I) ∧ kpair0_sat_l(t,i,j)⟫ using J
  obtainₛ D,_d,right := ⟪k,j ∈ κ | ∃ t ∈ W, ∃ i ∈ κ,
    rd_entry0_sat_l(t,k,I) ∧ kpair0_sat_l(t,i,j)⟫ using J
  refine ⟨C,D,?_⟩
  intro p x y rp rx ry
  obtain ⟨A,_,pa⟩ := lf.2.2 _ rp
  obtain ⟨E,ey,pe⟩ := hf.2.2 _ rp
  obtain ⟨i,ik,xi⟩ := gf.2.2 _ rx
  obtain ⟨j,jk,yj⟩ := gf.2.2 _ ry
  rw [gh_union_rel_iff Z gf hf pe xi yj]
  constructor
  · rintro ⟨t,pair,te⟩
    have tw := (py _).mp ey t te
    obtain ⟨k,kk,tk⟩ := inj.1.2.2 t tw
    obtain ⟨z,zr,zk⟩ := go k kk
    exact ⟨z,zr,(gh_union_eval_iff Z gf lf pa zk).mpr ((read _ _ _ _ _ pe pa tk).mp te),
      ⟨k,i,zk,xi,(left k i).mpr ⟨kk,ik,t,tw,j,jk,tk,pair⟩⟩,
      ⟨k,j,zk,yj,(right k j).mpr ⟨kk,jk,t,tw,i,ik,tk,pair⟩⟩⟩
  rintro ⟨z,_,hit,⟨k,u,zk,xu,ku⟩,⟨l,v,zl,yv,lv⟩⟩
  obtain rfl := gf.1.2 _ _ _ xi xu
  obtain rfl := gf.1.2 _ _ _ yj yv
  obtain rfl := gf.1.2 _ _ _ zk zl
  obtain ⟨_,_,t,_,b,_,tk,ib⟩ := (left _ _).mp ku
  obtain ⟨_,_,s,_,a,_,sk,aj⟩ := (right _ _).mp lv
  obtain rfl := inj.2 _ _ _ tk sk
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ib aj
  exact ⟨t,ib,(read _ _ _ _ _ pe pa tk).mpr ((gh_union_eval_iff Z gf lf pa zk).mp hit)⟩

#print axioms gh_union_coordinate_tests
end UltimateL.Intro.RankMarker
