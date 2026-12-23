import UltimateL_WoodinGHUnionOmegaOneBound

/-! The omega-ones in HOD of all seeds of relative Theta at most the SCS height omit a common countable ordinal of the original HOD. -/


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

def GhUnionOmegaOneGap (R δ : M.Domain) : Prop :=
  ∃ v κ i : H₁.Domain, H₁.IsOmega v ∧
    H₁.IsHartogsNumber (kp_pair_l (ZF.modelsKP W₁)) κ v ∧ H₁.mem i κ ∧
    ∀ B S, M.MemberSubset B R → ∀ s : Seed (M:=M) B R S, ∀ β, ThetaAt Z s β →
      M.MemberSubset β δ →
      let W := la_model_zf_l S Z s.transitive
      let L := hod_model_l W
      let E := ZFC.models_zf_l (hod_zfc W)
      ∀ u a : L.Domain, L.IsOmega u → L.IsHartogsNumber (kp_pair_l (ZF.modelsKP E)) a u →
        M.MemberSubset a.val.val i.val

variable (gap : GhIndexedGap Z w R θ I x f g) (many : GhUnionManyGaps Z w R θ I f g)
    (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
    (card : M.IsCardinal J δ)

include gap many un height card in
set_option maxHeartbeats 2400000 in
theorem gh_union_omega_one_gap : GhUnionOmegaOneGap Z R δ := by
  obtain ⟨v,r,D,_,lo,dr,small,sample⟩ := gh_union_count_seed_ods Z many un height card
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber W₁ (kp_pair_l (ZF.modelsKP W₁)) v
  obtain ⟨i,ik,unif⟩ := gh_union_omega_one_bound W₁ lo dr small hart
  refine ⟨v,κ,i,lo.1,hart,ik,?_⟩
  intro B S br s β bound le W L E u a hu ha
  obtain ⟨e,_,im,sub⟩ := gh_union_sample_inner_reals Z gap lo sample br s bound le
  obtain ⟨p,hp⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP E)) E hu
  have cut := unif E e u p a hp (sub u p hp) ha
  let j := ghHodIncl Z
  intro d da
  have de : M.mem d (e.map a).val := (im a).symm ▸ da
  obtain ⟨b,ba,rfl⟩ := (j.full (e.map a) d).mp de
  exact cut b ba

#print axioms gh_union_omega_one_gap
end UltimateL.Intro.RankMarker
