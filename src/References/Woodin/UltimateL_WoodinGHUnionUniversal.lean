import UltimateL_WoodinGHUnionCoordinates

/-! A uniformly represented ternary real relation naming all binary relations on any infinite cardinal of the union, including those external to its smaller relative models. -/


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

def GhUnionTriple (w R θ : M.Domain) (test : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  ∀ {a b c}, GhRealName (M:=M) w a → GhRealName (M:=M) w b → GhRealName (M:=M) w c →
    GhPointclass Z w R θ (fun x => test (a x) (b x) (c x))

include real ad dc th in
set_option maxHeartbeats 3800000 in
theorem gh_union_universal (inf : M.IsInfiniteCardinal J w κ) (norm : GhPresentedNorm Z w R θ κ)
    (pr : M.IsCartesianProduct J W κ κ) (py : M.IsPowerSetOf Y W) :
    ∃ G H, M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ ∧
      M.IsSetFunctionFromTo J H R Y ∧ M.IsSetSurjectiveOnto J H R Y ∧
      GhUnionTriple Z w R θ (GhUnionRel (M:=M) G H) := by
  obtain ⟨X,px⟩ := ZF.exists_powerSet Z κ
  obtain ⟨G,L,gf,go,lf,lo,cmp,eval⟩ := gh_union_power_names Z real ad dc th inf.1.1 norm px
  have id := ZF.exists_inclusionInjection Z J (show M.MemberSubset κ κ from fun _ => id)
  obtain ⟨I,inj⟩ := ZF.infinite_product_l J Z real.1 inf id id pr
  obtain ⟨H,hf,ho,read⟩ := gh_union_relation_names Z px py lf lo inj
  obtain ⟨C,D,law⟩ := gh_union_coordinate_tests Z py inj gf go lf hf read
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨A,ai⟩ := inf.2
  obtain ⟨d,dk,_⟩ := ai.1.2.2 o ow
  have pc B : GhBinaryTest Z w R θ (GhUnionCoord (M:=M) G B) :=
    gh_norm_binary_relation Z real ad dc th inf.1.1 ⟨d,dk⟩ gf go @cmp B
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  refine ⟨G,H,gf,go,hf,ho,?_⟩
  intro a b c na nb nc
  let body x z := GhUnionEval (M:=M) G L (a x) z ∧
    GhUnionCoord (M:=M) G C z (b x) ∧ GhUnionCoord (M:=M) G D z (c x)
  have pc' := gh_pc_ex Z real ad dc th co (body:=body)
    (gh_pc_and Z real ad dc th (eval (gh_real_comp Z real na co.1) co.2.1)
      (gh_pc_and Z real ad dc th (pc C co.2.1 (gh_real_comp Z real nb co.1))
        (pc D co.2.1 (gh_real_comp Z real nc co.1))))
  apply gh_pc_congr Z pc'
  intro x xf
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  exact (law _ _ _ (rr (na.2.2 _ xf)) (rr (nb.2.2 _ xf)) (rr (nc.2.2 _ xf))).symm

#print axioms gh_union_universal
end UltimateL.Intro.RankMarker
