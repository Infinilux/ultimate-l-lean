import UltimateL_WoodinSTRectangles
import UltimateL_WoodinGHLarsonNativeAddresses

/-! Replace on ordered pairs of indices, not on individual winning
strategies. The literal range of the internal function is small by
least-index preimages. Its union is exactly the strict comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R S C D δ ρ γ H L F Q c d z l r i j p q s u a b β : M.Domain}
variable {X E N B e η : M.Domain}
variable {μ P V W t I : M.Domain}

structure GhSTNativeFamily (w R δ S z I E : M.Domain) : Prop where
  small : M.CardinalLessOrEqual J I δ
  zero : ∀ i, ¬ M.mem i z
  nat : M.mem z w
  each : ∀ e, M.mem e I → GhSTNativeRow Z w δ S z e ∧ ∃ x, M.mem x R ∧ GhSTSpot Z e x z
  unionEq : ∀ x, M.mem x R → (M.mem x E ↔ ∃ e, M.mem e I ∧ GhSTSpot Z e x z)

set_option maxHeartbeats 2600000 in
theorem gh_st_native_family (real : Baire_d J w R) (fs : Fseq_space_d J w w S)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ)
    (bounded : GhSTBoundedCells Z w R δ S W) (ord : GhSTCellOrder Z w R δ W E) :
    ∃ z I, GhSTNativeFamily Z w R δ S z I E := by
  obtain ⟨C,D,z,l,r,kit⟩ := gh_st_pair_kit Z real fs
  obtain ⟨cells,μ,c,P,V,tb,law⟩ := bounded
  obtainₛ U,prod := ⟪δ × δ⟫ using J
  obtainₛ T,cut := ⟪t ∈ U | ∃ i j, kpair0_sat_l(t,i,j) ∧ i ∈ j⟫
  have parse t (ht : M.mem t T) : ∃ i j, M.mem i δ ∧ M.mem j δ ∧ M.mem i j ∧ KPair_d M t i j := by
    obtain ⟨tu,i,j,pr,ij⟩ := (cut t).mp ht
    obtain ⟨_,hi,_,hj,pr'⟩ := (prod t).mp tu
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ⟨i,j,hi,hj,ij,pr⟩
  obtainₛ I,ran,A,af,atA := ⟪t ∈ T ↦ e | GhSTRectBuild(w,δ,S,C,D,z,l,r,c,P,V,t,e)⟫ using J
  case total =>
    intro t ht
    obtain ⟨_,_,hi,hj,_,pr⟩ := parse t ht
    obtain ⟨e,p,_⟩ := gh_st_rect_build Z real fs inf wd kit tb law hi hj pr
    exact ⟨e,p⟩
  case unique =>
    exact fun _ _ _ _ h g => gh_st_rect_build_unique Z inf.1.1 tb h g
  have same := ZF.exists_inclusionInjection Z J (show M.MemberSubset δ δ from fun _ => id)
  obtain ⟨_,uf⟩ := ZF.infinite_product_l J Z real.1 inf same same prod
  obtain ⟨_,tf⟩ := ZF.exists_inclusionInjection Z J
    (show M.MemberSubset T U from fun t ht => ((cut t).mp ht).1)
  have size := ZF.exists_compositionInjection Z J tf uf
  have onto : M.IsSetSurjectiveOnto J A T I := by
    intro e ei
    obtain ⟨t,ht,p⟩ := (ran e).mp ei
    exact ⟨t,ht,(atA t e).mpr ⟨ht,p⟩⟩
  have info e (ei : M.mem e I) : GhSTNativeRow Z w δ S z e ∧
      ∃ i j, M.mem i δ ∧ M.mem j δ ∧ M.mem i j ∧
        ∀ x, M.mem x R → (GhSTSpot Z e x z ↔ GhSTRect Z w R W i j x) := by
    obtain ⟨t,ht,p⟩ := (ran e).mp ei
    obtain ⟨i,j,hi,hj,ij,pr⟩ := parse t ht
    obtain ⟨e',p',row,eq⟩ := gh_st_rect_build Z real fs inf wd kit tb law hi hj pr
    obtain rfl := gh_st_rect_build_unique Z inf.1.1 tb p p'
    exact ⟨row,i,j,hi,hj,ij,eq⟩
  refine ⟨z,I,gh_larson_surjective_image_le_ordinal Z inf.1.1 af onto size,kit.zero,kit.zw,?_,?_⟩
  · intro e ei
    obtain ⟨row,i,j,hi,hj,_,eq⟩ := info e ei
    obtain ⟨a,ar,ia⟩ := cells.1 i hi
    obtain ⟨b,br,jb⟩ := cells.1 j hj
    obtain ⟨x,xr,sp⟩ := gh_split_pair Z real ar br
    exact ⟨row,x,xr,(eq x xr).mpr ⟨a,ar,b,br,sp,ia,jb⟩⟩
  intro x xr
  constructor
  · intro xe
    obtain ⟨a,b,ar,br,sp,_⟩ := kit.decode x xr
    obtain ⟨i,hi,j,hj,ij,ia,jb⟩ := (ord.2 x xr a ar b br sp).mp xe
    obtain ⟨t,pr⟩ := J.total i j
    have ht := (cut t).mpr ⟨(prod t).mpr ⟨i,hi,j,hj,pr⟩,i,j,pr,ij⟩
    obtain ⟨e,p,_,eq⟩ := gh_st_rect_build Z real fs inf wd kit tb law hi hj pr
    exact ⟨e,(ran e).mpr ⟨t,ht,p⟩,(eq x xr).mpr ⟨a,ar,b,br,sp,ia,jb⟩⟩
  rintro ⟨e,ei,hit⟩
  obtain ⟨_,i,j,hi,hj,ij,eq⟩ := info e ei
  obtain ⟨a,ar,b,br,sp,ia,jb⟩ := (eq x xr).mp hit
  exact (ord.2 x xr a ar b br sp).mpr ⟨i,hi,j,hj,ij,ia,jb⟩

theorem gh_st_trace_native_family : GhTraced fun {N} W R => ∀ w θ δ S,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R → Theta (kp_pair_l (ZF.modelsKP W)) R θ →
    N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w δ → N.mem w δ → N.mem δ θ →
    Fseq_space_d (kp_pair_l (ZF.modelsKP W)) w w S →
    ∃ Y E z I, GhSTCells (M:=N) R δ Y ∧ GhSTCellOrder W w R δ Y E ∧ GhSTNativeFamily W w R δ S z I E := by
  intro V C cnt pc tr v R A S outer sub ub seed D w θ δ Words real th inf wd dt fs
  let W := la_model_zf_l S D seed.transitive
  obtain ⟨Y,E,bounded,order⟩ := gh_st_trace_bounded_cells V C cnt pc tr outer sub ub seed
    w θ δ Words real th inf wd dt fs
  obtain ⟨z,I,fam⟩ := gh_st_native_family W real fs inf wd bounded order
  exact ⟨Y,E,z,I,bounded.1,order,fam⟩

#print axioms gh_st_native_family
#print axioms gh_st_trace_native_family
end UltimateL.Intro.RankMarker
