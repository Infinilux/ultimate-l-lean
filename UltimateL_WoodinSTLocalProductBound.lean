import UltimateL_WoodinSTProductTest

/-! The product bound needed at the SCS-union cut follows from a
local, uniform reading of countable ordinals. The inputs concern
only L[S,x] and its local omega-two, never the cone quotient or a
choice of functions representing that quotient. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ S D μ κ z W V H γ q U ζ f g P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 3000000 in
theorem gh_st_product_norm (degrees : GhSDegrees S R D)
    (mu : GhSCone (M:=M) R D μ) (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (cc : FilterZF.Cc_d w D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (inner : GhBinaryTest Z w R θ (GhSIn (M:=M) S))
    (rows : GhSTLocalRows (M:=M) w S R V P) (lt : GhSTLocalTest Z w R θ P) :
    GhPresentedNorm Z w R θ γ := by
  obtain ⟨C,rangeTest,cover⟩ := gh_st_pointed_cover Z real ad dc th degrees mu ultra cc prod rows
  obtain ⟨F,codes⟩ := gh_st_real_product Z real degrees ultra prod rows cover
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have nc := gh_real_comp Z real co.1 co.1
  have ni := gh_real_comp Z real co.2.1 co.1
  have ne := gh_real_comp Z real co.1 co.2.1
  have nj := gh_real_comp Z real co.2.1 co.2.1
  obtain ⟨Y,pres,test⟩ := gh_st_cone_test Z real ad dc th @inner @rangeTest @lt nc ni ne nj
  refine ⟨F,Y,codes.1,codes.2.1,pres,?_⟩
  intro t tr x xr y yr code
  have tf := fn0_of_function_l K ((real.2 _).mp tr)
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ tf) code
  have ir := (real.2 _).mpr (fn0_function_l K (ni.2.2 _ tf))
  have jr := (real.2 _).mpr (fn0_function_l K (nj.2.2 _ tf))
  exact (test _ tf).trans (gh_st_product_order Z degrees mu ultra prod rows codes xr yr ir jr
    (spl _ (co.1.2.2 _ tf)) (spl _ (co.2.1.2.2 _ tf))).symm

include real ad dc th in
theorem gh_st_local_product_bound (idx : Kc_index_d J w f g)
    (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U ζ)
    (degrees : GhSDegrees S R D)
    (mu : GhSCone (M:=M) R D μ) (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (cc : FilterZF.Cc_d w D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (inner : GhBinaryTest Z w R θ (GhSIn (M:=M) S))
    (rows : GhSTLocalRows (M:=M) w S R V P) (lt : GhSTLocalTest Z w R θ P) :
    M.mem γ ζ := by
  have norm := gh_st_product_norm Z real ad dc th degrees mu ultra cc prod @inner rows @lt
  have og := prod.ordinal.ordinal
  exact (height γ).mpr ⟨gh_union_of_norm Z real idx ad dc th un og norm,og⟩

include real ad dc th in
theorem gh_st_local_obstruction (idx : Kc_index_d J w f g)
    (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U ζ)
    (wide : GhSTUnionProduct Z w R U ζ) :
    ∃ S ξ V, M.mem ξ ζ ∧ M.MemberSubset S ξ ∧ M.mem ξ U ∧ M.mem S U ∧
      (∀ d a, Rd_entry_d d a V ↔ (∃ x, M.mem x R ∧ GhSDegree S R x d) ∧
        GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d a) ∧
      ¬ (GhBinaryTest Z w R θ (GhSIn (M:=M) S) ∧
        ∃ P, GhSTLocalRows (M:=M) w S R V P ∧ GhSTLocalTest Z w R θ P) := by
  obtain ⟨S,ξ,D,μ,κ,z,W,V,H,γ,q,xz,sub,xu,su,degrees,mu,ultra,cc,prod,zg⟩ := wide
  refine ⟨S,ξ,V,xz,sub,xu,su,fun d a =>
    (prod.values d a).trans (and_congr (degrees d) Iff.rfl),?_⟩
  rintro ⟨inner,P,rows,lt⟩
  have gz := gh_st_local_product_bound Z real ad dc th idx un height degrees mu ultra cc prod @inner rows @lt
  exact KP.mem_irrefl_d K γ (prod.ordinal.ordinal.transitive ζ zg γ gz)

#print axioms gh_st_product_norm
#print axioms gh_st_local_product_bound
#print axioms gh_st_local_obstruction
end UltimateL.Intro.RankMarker
