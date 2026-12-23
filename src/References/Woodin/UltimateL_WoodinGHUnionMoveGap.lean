import UltimateL_WoodinGHUnionNestedClass

/-! Move the generating failure through the canonical isomorphism to an actual relative model of the outside ZFC universe. -/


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

include gap reals sub s₀ in
set_option maxHeartbeats 4700000 in
theorem gh_union_relocate_gap (gen : GhGeneratingTests (M:=M) R x f g)
    (e : FullMap N₀ M) (onto : Function.Surjective e.map) (hr : e.map r₀ = R) :
    ∃ (v b q y i j : N₀.Domain), e.map v=w ∧ e.map y=x ∧ e.map i=f ∧ e.map j=g ∧
      GhIndexedGap W₀ v r₀ b q y i j ∧ GhGeneratingTests (M:=N₀) r₀ y i j := by
  subst R
  have inner : Im_d e.map := ⟨e.inj,e.full,fun a _ => onto a⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W₀ inner (r:=r₀) gap.real
  have ev := KP.kp_omega_image_eq_l (ZF.modelsKP W₀) K e.map e.inj e.full hv.1 gap.real.1
  have high : Baire_d J (e.map v) (e.map r₀) := ev.symm ▸ gap.real
  obtain ⟨i,j,idx⟩ := kc_index_exists_l W₀ hv.1
  have up := idx.image_l W₀ Z e.map e.inj e.full hv.1
  rw [ev] at up
  obtain ⟨hf,hg⟩ := gh_index_unique Z up gap.idx
  obtain ⟨q,fq⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W₀)) W₀ hv.1 v
  obtain ⟨b,hb⟩ := theta_exists W₀ r₀
  have finite : Fseq_space_d J (e.map v) (e.map v) I := ev.symm ▸ gap.finite
  have mn := gh_degree_minimum_down Z W₀ e high hv finite fq gap.minimum
  have aux := gh_union_ad_down Z W₀ e hv high inner gap.ad
  have dep := gh_relative_dc C₀ reals sub s₀ v hv.1
  obtain ⟨y,hy⟩ := onto x
  have yr := e.mem.mp (show M.mem (e.map y) (e.map r₀) from hy.symm ▸ gap.xr)
  have od : Od_d (M:=N₀) y := by
    let ρ : Env N₀ 1 := ⟨fun _ => y,fun _ => y⟩
    have h : Od_d (M:=M) (e.map y) := hy.symm ▸ gap.od
    have iso := formula_image_l e.map onto (fun _ _ => e.mem.symm) (od_m .newest) ρ
    exact (od_sat_l ρ .newest).mp (iso.mpr ((od_sat_l (image_env_l e.map ρ) .newest).mpr h))
  refine ⟨v,b,q,y,i,j,ev,hy,hf,hg,⟨hv,aux,dep,hb,gh_union_seed_self D₀ s₀ sub,
    fq,mn,yr,od,idx,?_,?_⟩,?_⟩
  · obtain ⟨E,er,yes⟩ := gap.start
    obtain ⟨a,ea⟩ := onto E
    refine ⟨a,(image_subset_iff_l e.map e.inj e.full).mp (ea.symm ▸ er),?_⟩
    apply (gh_union_decoder_iff e decode decode_closed a r₀ y i j).mpr
    rw [ea,hy,hf,hg]
    exact yes
  · apply gh_union_miss_down Z W₀ e hv high (θ:=θ) gap.ad (ev.symm ▸ gap.dc)
      gap.theta aux dep hb
    rw [ev,hy,hf,hg]
    exact gap.miss
  intro φ cl E er yes T t z
  apply (gh_union_inner_la Z W₀ e inner T z).mpr
  have hit := (gh_union_decoder_iff e φ cl E r₀ y i j).mp yes
  rw [hy,hf,hg] at hit
  exact gen φ cl (e.map E) ((image_subset_iff_l e.map e.inj e.full).mpr er) hit
    (e.map T) (t.image Z W₀ inner) (e.map z)

#print axioms gh_union_relocate_gap
end UltimateL.Intro.RankMarker
