import UltimateL_WoodinSTHeightObstruction

/-! The obstruction at the actual union height, in the same generated
model of the original trace. The ordinal ζ is the height of the SCS
quotient union (distinct in definition from the width supremum δ). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_option maxHeartbeats 4000000 in
theorem gh_st_trace_union_product : GhTraced fun {N} W R => ∃ w θ δ,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R ∧ Theta (kp_pair_l (ZF.modelsKP W)) R θ ∧
    GhSTWidthSup W w R θ δ ∧ (GhSTWidth W w R δ ∨
      ∀ f g U ζ, Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g → GhSCSUniverse W w R f g U →
        GhUnionHeight (M:=N) U ζ → N.IsCardinal (kp_pair_l (ZF.modelsKP W)) ζ →
        N.mem w ζ ∧ N.MemberSubset ζ δ ∧ N.mem ζ θ ∧ GhSTUnionProduct W w R U ζ) := by
  intro V C cnt pc tr v R A S outer sub ub seed D
  let N := relativeModel D S
  let W := la_model_zf_l S D seed.transitive
  let a : N.Domain := ⟨A,seed.contains_left D⟩
  let U := seed.real D
  obtain ⟨s,hs⟩ := seed_exists W a U
  have whole : ∀ x, La_d s x := by
    have same : s.val = S := (hs.image D W (la_inner_l D seed.transitive)).unique D seed
    have eq : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : N.Domain) := Subtype.ext same
    rw [eq]
    exact la_model_all_l D seed.transitive
  obtain ⟨ad,_,w,θ,real,th,dc,det⟩ := gh_traced_local_ad_plus_checked V C cnt pc tr outer sub ub seed
  obtain ⟨δ,sup⟩ := gh_st_width_supremum W (A:=a) (R:=U) real ad dc (fun y hy => sub y.val hy) hs whole th
  refine ⟨w,θ,δ,real,th,sup,?_⟩
  by_cases hit : GhSTWidth W w U δ
  · exact .inl hit

  right
  intro f g U' ζ idx un height card
  obtain ⟨wz,zd,zt⟩ := gh_st_height_cut W real idx ad dc th sup un height card
  have inf : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w ζ :=
    ⟨card,ZF.exists_inclusionInjection W _ (card.1.transitive.memberSubset wz)⟩
  obtain ⟨Words,fs⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W)) W real.1 w
  obtain ⟨Y,E,z,I,cells,ord,fam⟩ := gh_st_trace_native_family V C cnt pc tr outer sub ub seed
    w θ ζ Words real th inf wz zt fs
  obtain ⟨V',allCodes⟩ := gh_st_simultaneous W real ad dc inf wz fs fam
  exact ⟨wz,zd,zt,gh_st_height_product W real idx ad dc th det sup un height card cells ord allCodes hit⟩

#print axioms gh_st_trace_union_product
end UltimateL.Intro.RankMarker
