import UBSuslinPullback
import UltimateL_WoodinGHDiagonalBound
import UltimateL_WoodinGHProgramCodes
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Sealing.Reduction InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The actual definable tree-on relation from the original library is
exactly ordinary projection when the Baire carrier is supplied. -/
theorem tree_on_iff {w R P Y : M.Domain} (real : Baire_d J w R) :
    GhTreeOn Z w R Y P ↔ GhOrdinaryProjection Z w P Y := by
  constructor
  · rintro ⟨Q,H,T,pair,space,tree,read⟩
    exact ⟨Q,H,T,pair,space,tree,fun x xf => read x ((real.2 x).mpr (fn0_function_l K xf))⟩
  · rintro ⟨Q,H,T,pair,space,tree,read⟩
    exact ⟨Q,H,T,pair,space,tree,fun x xr => read x (fn0_of_function_l K ((real.2 x).mp xr))⟩

set_predicate PreimageRun / preimageRun_m (R L B c Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ R ∧ ∃ y ∈ R, GhRun(L,c,x,y) ∧ y ∈ B⟫

/-- If some set B is not Suslin, every Suslin set continuously reduces
with positive sign to its exact complement. This only uses ordinary AD
and the actual ordinary-tree pullback construction. -/
theorem suslin_below_non_suslin {w R θ B C Y P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (br : M.MemberSubset B R) (cy : Cm_d R B C) (yr : M.MemberSubset Y R)
    (ord : M.IsOrdinal P) (yes : GhOrdinaryProjection Z w P Y)
    (no : ¬ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B) :
    Reduces (M:=M) w R Y C := by
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨p,pt,tree⟩ := gh_small_suslin_projection Z real th ord yes
  -- Wadge comparison applied with A=C, B=Y, and its complement B.
  have cr : M.MemberSubset C R := fun x xc => ((cy x).mp xc).1
  have bc : Cm_d R C B := by
    intro x
    constructor
    · intro xb
      exact ⟨br x xb,fun xc => ((cy x).mp xc).2 xb⟩
    · rintro ⟨xr,nc⟩
      exact Classical.byContradiction fun nb => nc ((cy x).mpr ⟨xr,nb⟩)
  apply (unary_wadge_semilinearity_of_ad Z real ad C Y B cr yr bc).resolve_right
  rintro ⟨f,map,law⟩
  have cont := (gh_continuous_iff_prefix_map Z real index).mpr map
  have ip : Ip_d J R f Y B := by
    intro x
    constructor
    · intro xb
      obtain ⟨y,yr,xy⟩ := cont.1.2.2 x (br x xb)
      exact ⟨br x xb,y,xy,(law x (br x xb) y yr xy).mp xb⟩
    · rintro ⟨xr,y,xy,yy⟩
      exact (law x xr y (cont.1.output_mem_of_pairMember xy) xy).mpr yy
  obtain ⟨b,bt,tp⟩ := suslin_preimage Z real th pt index cont ip tree
  exact no ⟨b,th.1.mem bt,tp⟩

set_option maxHeartbeats 1500000 in
/-- The family of all Suslin sets (arbitrary original ordinal alphabet)
is the range of one internal partial function on the reals, provided
some actual subset of reals is not Suslin. -/
theorem all_suslin_real_covered {w R θ B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (br : M.MemberSubset B R)
    (no : ¬ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B) :
    ∃ C,(∀ Y,M.mem Y C ↔ M.MemberSubset Y R ∧ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p Y) ∧
      GhPoolCover Z R C := by
  obtainₛ V,v := ⟪𝒫(R)⟫
  obtainₛ C,c := ⟪Y ∈ V | ∃ p ∈ θ, GhTreeOn(w,R,Y,p)⟫ using J
  have fam Y : M.mem Y C ↔ M.MemberSubset Y R ∧ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p Y := by
    constructor
    · rintro yc
      obtain ⟨yv,p,pt,yes⟩ := (c Y).mp yc
      exact ⟨(v Y).mp yv,p,th.1.mem pt,(tree_on_iff Z real).mp yes⟩
    · rintro ⟨yr,p,ord,yes⟩
      obtain ⟨q,qt,qy⟩ := gh_small_suslin_projection Z real th ord yes
      exact (c Y).mpr ⟨(v Y).mpr yr,q,qt,(tree_on_iff Z real).mpr qy⟩
  obtainₛ D,d := ⟪x ∈ R | x ∉ B⟫
  obtain ⟨L,resp⟩ := gh_responses Z real
  obtainₛ W,w := ⟪R ∪ C⟫
  obtainₛ G,rel,read := ⟪r,Y ∈ W | r ∈ R ∧ Y ∈ C ∧ PreimageRun(R,L,D,r,Y)⟫ using J
  refine ⟨C,fam, G,⟨rel.1,?_⟩,?_⟩
  · intro r Y Y' ry ry'
    have a := ((read r Y).mp ry).2.2.2.2
    have b := ((read r Y').mp ry').2.2.2.2
    exact Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm
  · intro Y yc
    obtain ⟨yr,p,ord,proj⟩ := (fam Y).mp yc
    obtain ⟨f,map,law⟩ := suslin_below_non_suslin Z real ad th br d yr ord proj no
    obtain ⟨r,rr,run⟩ := resp f map
    refine ⟨r,rr,(read r Y).mpr ⟨(w r).mpr (.inl rr),(w Y).mpr (.inr yc),rr,yc,?_⟩⟩
    intro x
    constructor
    · intro xy
      have xr := yr x xy
      obtain ⟨y,yr,fy⟩ := map.1.2.1 x xr
      exact ⟨xr,y,yr,(run x y xr yr).mpr fy,(law x xr y yr fy).mp xy⟩
    · rintro ⟨xr,y,yr,h,yD⟩
      exact (law x xr y yr ((run x y xr yr).mp h)).mpr yD

/-- A single alphabet bound for all Suslin sets in a principal model.
No choice of trees is used: only their least alphabet bounds. -/
theorem all_suslin_bounded {w R θ B A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ x,La_d S x)
    (br : M.MemberSubset B R)
    (no : ¬ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B) :
    ∃ η,M.mem η θ ∧ ∀ Y,M.MemberSubset Y R → ∀ p,M.IsOrdinal p → GhOrdinaryProjection Z w p Y →
      ∃ q,M.mem q η ∧ GhOrdinaryProjection Z w q Y := by
  obtain ⟨C,fam,cover⟩ := all_suslin_real_covered Z real ad th br no
  obtainₛ V,v := ⟪C ∪ θ⟫
  obtainₛ W,_rel,law := ⟪Y,p ∈ V | GhTreeOn(w,R,Y,p)⟫ using J
  have total Y (yc : M.mem Y C) : ∃ p,M.mem p θ ∧ Rd_entry_d Y p W := by
    obtain ⟨_,p,ord,proj⟩ := (fam Y).mp yc
    obtain ⟨q,qt,tree⟩ := gh_small_suslin_projection Z real th ord proj
    exact ⟨q,qt,(law Y q).mpr ⟨(v Y).mpr (.inl yc),(v q).mpr (.inr qt),(tree_on_iff Z real).mpr tree⟩⟩
  obtain ⟨η,et,bd⟩ := gh_cover_rank_bound Z real sub seed all th cover total
  refine ⟨η,et,?_⟩
  intro Y yr p ord proj
  obtain ⟨q,qe,yq⟩ := bd Y ((fam Y).mpr ⟨yr,p,ord,proj⟩)
  exact ⟨q,qe,(tree_on_iff Z real).mp ((law Y q).mp yq).2.2⟩

#print axioms tree_on_iff
#print axioms suslin_below_non_suslin
#print axioms all_suslin_real_covered
#print axioms all_suslin_bounded
end UltimateL.HODSeat.UBScaleSource
