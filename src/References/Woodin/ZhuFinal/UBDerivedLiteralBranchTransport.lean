import UBDerivedProbeUnionHit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M N:Structure.{0}} (Z:M.Models ZF)(ZN:N.Models ZF)(e:FullMap M N)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
local_alias "L"=>ZF.modelsKP ZN
local_alias "J"=>kp_pair_l L
set_option maxHeartbeats 4000000

include Z ZN in
theorem vp_literal_left_projection_image {w A x b:M.Domain}:
    M.IsLeftFunctionProjection I x b w A↔N.IsLeftFunctionProjection J (e.map x) (e.map b) (e.map w) (e.map A):=by
  have entry {i v f:M.Domain}:Rd_entry_d i v f↔Rd_entry_d (e.map i) (e.map v) (e.map f):=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZN.1 _ _ _
  constructor
  · intro h
    refine ⟨image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair L) e.map e.inj e.full h.1,?_⟩
    intro k z
    constructor
    · intro kz
      obtain ⟨k₀,z₀,kz₀,rfl,rfl⟩:=image_entry_pull_l K ZN.1 e.map e.inj e.full kz
      obtain ⟨a,y,ka,za⟩:=(h.2 k₀ z₀).mp kz₀
      exact ⟨e.map a,e.map y,entry.mp ka,image_kpair_l e.map e.full za⟩
    · rintro ⟨a,y,ka,za⟩
      obtain ⟨k₀,a₀,ka₀,rfl,rfl⟩:=image_entry_pull_l K ZN.1 e.map e.inj e.full ka
      obtain ⟨z₀,y₀,za₀,rfl,rfl⟩:=image_kpair_pull_l K ZN.1 e.map e.inj e.full za
      exact entry.mp ((h.2 k₀ z₀).mpr ⟨a₀,y₀,ka₀,za₀⟩)
  · intro h
    refine ⟨fn0_function_l K ((rq_fn_image_l Z ZN e.map e.inj e.full w A x).mpr (fn0_of_function_l L h.1)),?_⟩
    intro k z
    constructor
    · intro kz
      obtain ⟨a,y,ka,za⟩:=(h.2 (e.map k) (e.map z)).mp (entry.mp kz)
      obtain ⟨k₀,a₀,ka₀,ek,rfl⟩:=image_entry_pull_l K ZN.1 e.map e.inj e.full ka
      obtain ⟨z₀,y₀,za₀,ez,rfl⟩:=image_kpair_pull_l K ZN.1 e.map e.inj e.full za
      exact ⟨a₀,y₀,e.inj ek ▸ ka₀,e.inj ez ▸ za₀⟩
    · rintro ⟨a,y,ka,za⟩
      exact entry.mpr ((h.2 (e.map k) (e.map z)).mpr ⟨e.map a,e.map y,entry.mp ka,image_kpair_l e.map e.full za⟩)

omit Z ZN in
theorem vp_literal_branch_image {F T b:M.Domain}:Branch_d F T b↔Branch_d (e.map F) (e.map T) (e.map b):=by
  constructor
  · intro h v vf vb
    obtain ⟨u,uf,rfl⟩:=(e.full F v).mp vf
    exact e.mem.mpr (h u uf ((image_subset_iff_l e.map e.inj e.full).mp vb))
  · intro h v vf vb
    exact e.mem.mp (h (e.map v) (e.mem.mpr vf) ((image_subset_iff_l e.map e.inj e.full).mpr vb))

#print axioms vp_literal_left_projection_image
#print axioms vp_literal_branch_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
