import UltimateL_WoodinGHUnionTopSample

/-! Compute the passing reals themselves in the outside universe. The complement of its canonical failure set is countable there, not merely in a larger model. -/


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


variable {V₁ : Structure.{0}} (C₁ : V₁.Models ZFC)
    (cnt : ∃ h : Nat → V₁.Domain, Function.Surjective h)
local_alias "D₁" => ZFC.models_zf_l C₁
local_alias "J₁" => pairs C₁
variable (pc : Wd_proper_d J₁) {w₁ R₁ Γ₁ A₁ S₁ P₁ : V₁.Domain}
    (rv : Baire_d J₁ w₁ R₁) (good : TopGamma (M:=V₁) w₁ R₁ Γ₁)
    (trace₁ : Trace (M:=V₁) R₁ Γ₁)
    (tr₁ : V₁.SatisfiesSentence traceSentence)

include cnt pc rv good trace₁ in
theorem gh_union_count_pass :
    ∃ B, V₁.mem B Γ₁ ∧ V₁.CardinalLessOrEqual J₁ B w₁ ∧
      (∀ x, V₁.mem x B ↔ V₁.mem x R₁ ∧ RealCapture D₁ R₁ Γ₁ x) ∧
      (∀ x, V₁.mem x B ↔ V₁.mem x R₁ ∧ GhFixedPass C₁ w₁ R₁ x) := by
  obtain ⟨S,_,⟨i,inj⟩,sample⟩ := gh_union_capture_sample C₁ cnt pc rv good trace₁
  obtain ⟨P,pg,_,_,miss⟩ := gh_ambient_omission C₁ cnt pc rv good trace₁
  obtain ⟨B,bg,neg⟩ := ground_compl D₁ rv good pg
  have br := ((good B).mp bg).1
  have law (x) : V₁.mem x B ↔ V₁.mem x R₁ ∧ RealCapture D₁ R₁ Γ₁ x := by
    constructor
    · intro xb
      have xr := br x xb
      exact ⟨xr,Classical.byContradiction fun no => (neg x xr).mp xb ((miss x).mpr ⟨xr,no⟩)⟩
    rintro ⟨xr,hit⟩
    exact (neg x xr).mpr (fun xp => ((miss x).mp xp).2 hit)
  have bs : V₁.MemberSubset B S := fun x h => sample x ((law x).mp h).1 ((law x).mp h).2
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection D₁ J₁ bs
  exact ⟨B,bg,ZF.exists_compositionInjection D₁ J₁ inc inj,law,fun x =>
    (law x).trans (and_congr_right fun xr => (gh_ambient_pass_iff C₁ cnt pc rv good trace₁ xr).symm)⟩

include cnt pc rv tr₁ in
theorem gh_union_count_pass_of_trace :
    ∃ B, V₁.CardinalLessOrEqual J₁ B w₁ ∧
      ∀ x, V₁.mem x B ↔ V₁.mem x R₁ ∧ GhFixedPass C₁ w₁ R₁ x := by
  obtain ⟨v,U,Γ,lo,g,tr⟩ := (satisfies_trace D₁).mp tr₁
  have ev := lo.1.eq_l C₁.1 rv.1
  subst v
  have eu := baire_unique_l J₁ C₁.1 lo rv
  subst U
  obtain ⟨B,_,small,_,law⟩ := gh_union_count_pass C₁ cnt pc rv g tr
  exact ⟨B,small,law⟩

#print axioms gh_union_count_pass
#print axioms gh_union_count_pass_of_trace
end UltimateL.Intro.RankMarker
