import UltimateL_WoodinGHUnionOmegaOneGap

/-! A cofinality test for the HOD omega-ones of small real-set seeds suffices for the original derivation. There is no new assumption in the countability and bound theorems. -/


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

def GhUnionOmegaCofinal (R δ : M.Domain) : Prop :=
  ∀ v κ i : H₁.Domain, H₁.IsOmega v →
    H₁.IsHartogsNumber (kp_pair_l (ZF.modelsKP W₁)) κ v → H₁.mem i κ →
    ∃ B S, M.MemberSubset B R ∧ ∃ s : Seed (M:=M) B R S, ∃ β, ThetaAt Z s β ∧
      M.MemberSubset β δ ∧
      let W := la_model_zf_l S Z s.transitive
      let L := hod_model_l W
      let E := ZFC.models_zf_l (hod_zfc W)
      ∃ u a : L.Domain, L.IsOmega u ∧ L.IsHartogsNumber (kp_pair_l (ZF.modelsKP E)) a u ∧
        M.mem i.val a.val.val

theorem gh_union_omega_cofinal_excludes (cof : GhUnionOmegaCofinal Z R δ)
    (bad : GhUnionOmegaOneGap Z R δ) : False := by
  obtain ⟨v,κ,i,hv,hκ,ik,cut⟩ := bad
  obtain ⟨B,S,br,s,β,th,le,u,a,hu,ha,ia⟩ := cof v κ i hv hκ ik
  exact KP.mem_irrefl_d K i.val (cut B S br s β th le u a hu ha i.val ia)

def GhUnionTracedCofinal : Prop :=
  GhTraced fun {L} W R => ∀ w f g U δ, Baire_d (kp_pair_l (ZF.modelsKP W)) w R →
    Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g →
    GhSCSUniverse W w R f g U → GhUnionHeight (M:=L) U δ → GhUnionOmegaCofinal W R δ

set_option maxHeartbeats 2300000 in
theorem gh_union_separation_of_omega_cofinal (cof : GhUnionTracedCofinal) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_union_separation_of_no_many_gaps
  rintro ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,v,θ,I,x,f,g,_,gap,many⟩
  let B := la_model_zf_l S (ZFC.models_zf_l C) t.transitive
  obtain ⟨U,un⟩ := gh_parameter_universe B gap.real gap.idx
  obtain ⟨δ,ht,card,_,_⟩ := gh_union_height B gap.real gap.idx gap.ad gap.dc gap.theta un
  exact gh_union_omega_cofinal_excludes B
    (cof V C cnt u.woodins tr real sub ub t v f g U δ gap.real gap.idx un ht)
    (gh_union_omega_one_gap B gap many un ht card)

#print axioms gh_union_omega_cofinal_excludes
#print axioms gh_union_separation_of_omega_cofinal
end UltimateL.Intro.RankMarker
