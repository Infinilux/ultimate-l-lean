import UltimateL_WoodinGHPresentedAdjunctionExact
/-! A uniformly presented family of subsets of an internally real-named
old carrier is itself an internal function and has an internal range.
No uniformization or ordinal-definable section choice is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g P T F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    {rule : M.Domain → M.Domain → Prop} {u : M.Domain → M.Domain}
    (wf : Wc_map_d R P T F)
    (sub : ∀ k, M.mem k R → M.MemberSubset (u k) T)
    (read : ∀ k b y, M.mem k R → Rd_entry_d b y F → (rule k b ↔ M.mem y (u k)))

set_predicate GhSubsetFamilyColumn / ghSubsetFamilyColumn_m (w R f g F W k z) in M :=
  ⟪∀ y, y ∈ z ↔ ∃ b ∈ R, rd_entry0_sat_l(b,y,F) ∧ ∃ c ∈ W, GhCodePair(w,f,g,k,b,c)⟫

include real ad dc th idx wf sub read in
set_option maxHeartbeats 1300000 in
theorem gh_internalize_presented_family (pr : GhBinaryTest Z w R θ rule) :
    ∃ D C U, M.IsSetFunctionFromTo J C R D ∧ M.IsSetSurjectiveOnto J C R D ∧
      (∀ k, M.mem k R → ∀ y, Rd_entry_d k y C ↔ y = u k) ∧
      (∀ y, M.mem y D ↔ ∃ k, M.mem k R ∧ y = u k) ∧
      (∀ z, M.mem z U ↔ M.mem z T ∨ M.mem z D) ∧ M.TransitiveSet U := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  obtain ⟨W,_,hit⟩ := gh_pc_paired_image Z real ad dc th co top (Q := rule) @pr f g
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have col k (kr : M.mem k R) z : GhSubsetFamilyColumn (M := M) w R f g F W k z ↔ z = u k := by
    have spec y : M.mem y (u k) ↔ ∃ b, M.mem b R ∧ Rd_entry_d b y F ∧ ∃ c, M.mem c W ∧ GhCodePair w f g k b c := by
      constructor
      · intro m
        obtain ⟨b,br,by'⟩ := wf.onto y (sub k kr y m)
        obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf k kr) (rf b br)
        exact ⟨b,br,by',c,(hit c pc.1).mpr ⟨k,kr,b,br,pc,(read k b y kr by').mpr m⟩,pc⟩
      · rintro ⟨b,br,by',c,cw,cc⟩
        obtain ⟨k',kr',b',br',pc,r⟩ := (hit c cc.1).mp cw
        obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf k kr) (rf b br) (rf k' kr') (rf b' br') cc pc
        exact (read k b y kr by').mp r
    exact ⟨fun h => Z.1.eq_of_same_members _ _ fun y => (h y).trans (spec y).symm,
      fun e => e ▸ spec⟩
  obtainₛ V,pow := ⟪𝒫(T)⟫
  obtainₛ D,dr := ⟪z ∈ V | ∃ k ∈ R, GhSubsetFamilyColumn(w,R,f,g,F,W,k,z)⟫
  have dr' y : M.mem y D ↔ ∃ k, M.mem k R ∧ y = u k := by
    constructor
    · rintro dy
      obtain ⟨_,k,kr,col'⟩ := (dr y).mp dy
      exact ⟨k,kr,(col k kr y).mp col'⟩
    · rintro ⟨k,kr,rfl⟩
      exact (dr _).mpr ⟨(pow _).mpr (sub k kr),k,kr,(col k kr _).mpr rfl⟩
  obtainₛ (point) C,cf,cr := ⟪k ∈ R ↦ y ∈ D | GhSubsetFamilyColumn(w,R,f,g,F,W,k,y)⟫ using J
  case value =>
    intro k kr
    exact ⟨u k,(dr' _).mpr ⟨k,kr,rfl⟩,(col k kr _).mpr rfl,fun y hy => ((col k kr y).mp hy).symm⟩
  have cr' k (kr : M.mem k R) y : Rd_entry_d k y C ↔ y = u k := by
    exact (cr k y).trans ((and_iff_right kr).trans (col k kr y))
  obtainₛ U,un := ⟪T ∪ D⟫
  refine ⟨D,C,U,cf,?_,cr',dr',un,?_⟩
  · intro y yd
    obtain ⟨k,kr,eq⟩ := (dr' y).mp yd
    exact ⟨k,kr,(cr' k kr y).mpr eq⟩
  · intro z zu a az
    apply (un a).mpr
    apply Or.inl
    rcases (un z).mp zu with zt|zd
    · exact wf.transitive z zt a az
    · obtain ⟨k,kr,rfl⟩ := (dr' z).mp zd
      exact sub k kr a az

#print axioms gh_internalize_presented_family
end UltimateL.Intro.RankMarker
