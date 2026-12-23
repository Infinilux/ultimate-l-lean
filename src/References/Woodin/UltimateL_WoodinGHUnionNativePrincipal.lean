import UltimateL_WoodinGHUnionMoveGap

/-! The principal seed of the indexed gap is UB in the common outside universe. In its actual one-step relative model the very same real and indices witness a generating gap. -/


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

variable {V₀ : Structure.{0}} (C₀ : V₀.Models ZFC)
    {ω₀ R₀ A₀ S₀ : V₀.Domain} (reals : Baire_d (pairs C₀) ω₀ R₀)
    (sub : V₀.MemberSubset A₀ R₀) (s₀ : Seed (M:=V₀) A₀ R₀ S₀)
local_alias "D₀" => ZFC.models_zf_l C₀
local_alias "N₀" => relativeModel D₀ S₀
local_alias "W₀" => la_model_zf_l S₀ D₀ s₀.transitive
local_alias "r₀" => s₀.real D₀

include reals sub s₀ in
set_option maxHeartbeats 5400000 in
theorem gh_union_native_principal
    (tr : V₀.SatisfiesSentence traceSentence) (ub : UniversalBaire (M:=V₀) ω₀ R₀ A₀)
    {v b q y i j B T : N₀.Domain}
    (miss : GhIndexedGap W₀ v r₀ b q y i j) (pt : GhPrincipalPoint W₀ r₀ b q y B T) :
    let t := pt.2.1.image D₀ W₀ (la_inner_l D₀ s₀.transitive)
    let L := relativeModel D₀ T.val
    let D := la_model_zf_l T.val D₀ t.transitive
    let U := t.real D₀
    V₀.MemberSubset B.val R₀ ∧ UniversalBaire (M:=V₀) ω₀ R₀ B.val ∧
      ∃ (w θ I x f g : L.Domain), w.val=v.val ∧ x.val=y.val ∧ f.val=i.val ∧ g.val=j.val ∧
        GhIndexedGap D w U θ I x f g ∧ GhGeneratingTests (M:=L) U x f g := by
  let h := la_inner_l D₀ s₀.transitive
  let t := pt.2.1.image D₀ W₀ h
  have br : V₀.MemberSubset B.val R₀ := (image_subset_iff_l _ h.inj h.full).mpr pt.1
  have good := gh_union_trace_closed D₀ s₀ sub tr reals ub br B.property
  obtain ⟨v',b',q',y',i',j',hv,hy,hi,hj,_,miss',gen⟩ := gh_union_principal_gap W₀ miss pt
  obtain ⟨e,onto,comm,er⟩ := gh_union_nested_iso D₀ s₀ pt.2.1
  let E := la_model_zf_l T W₀ pt.2.1.transitive
  obtain ⟨w,θ,I,x,f,g,ew,ex,ef,eg,yes,all⟩ :=
    gh_union_relocate_gap E miss' C₀ reals br t gen e onto er
  have val (u : (relativeModel D₀ T.val).Domain) (z : (relativeModel W₀ T).Domain)
      (a : N₀.Domain) (eq : e.map u=z) (az : z.val=a) : u.val=a.val := by
    rw [← comm u,eq,az]
  exact ⟨br,good,w,θ,I,x,f,g,val _ _ _ ew hv,val _ _ _ ex hy,val _ _ _ ef hi,
    val _ _ _ eg hj,yes,all⟩

#print axioms gh_union_native_principal
end UltimateL.Intro.RankMarker
