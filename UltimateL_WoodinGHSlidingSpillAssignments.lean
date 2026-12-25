import UltimateL_WoodinGHSlidingSpillRank
import UltimateL_WoodinGHSlidingSpillProduct
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 2650000 in
/-- Every individual original assignment is already in each limit
layer above ζ, including the first such layer. Its membership tape
is a subset of ω × V_{ω+1}, so it is read from one real set in Jζ. -/
theorem gh_sliding_spill_rows
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (xu : M.mem X U) (rank : Vr_d U α X)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (assign : GhRelativeAssignments Z U w X D)
    (zi : M.mem ζ i) (ib : M.mem i β) (li : M.IsLimitOrdinal i) (jl : Ja_d S i L) :
    M.mem X L ∧ M.MemberSubset D L := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have keep := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have ru := plain_jensen_limit_rud Z lim lev
  have tl := ja_transitive_l S P₀ tr jl.2
  have lu := ja_mem_l S P₀ ib jl.2 lev.2
  have wl := ja_ordinal_subset_l P₀ tr li.1 jl.2 w (li.1.transitive ζ zi w wz)
  obtain ⟨Q,hq⟩ := ja_value_exists_l S P₀ ζ
  have jq : Ja_d S ζ Q := ⟨lz.1,hq⟩
  have ql := ja_mono_l S P₀ (li.1.transitive ζ zi) hq jl.2
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have rq := ja_seed_l S P₀ hq R rs
  have xl := (gh_sliding_spill_rank Z real idx dc xr keep xu rank sw st jq).2 i L zi li jl
  obtain ⟨P,px,rt,eq⟩ := gh_pack_previous Z tu ru xu rank st
  obtain ⟨pq,sub⟩ := gh_sliding_spill_previous Z real idx dc xr keep jq (tu X xu P px) rt sw
  obtain ⟨G,gq,onto,single⟩ := gh_sliding_spill_hf Z real lz wz tr jq rq pq sub
  obtain ⟨B,F,bq,bprod,fq,covers,uniq⟩ :=
    gh_sliding_spill_product Z real lz wz tr jq rq pq gq onto single
  have agree := gh_sliding_spill_real_sets Z real idx xr keep jq
  obtain ⟨C,cl,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z li jl) wl xl
  refine ⟨xl,?_⟩
  intro y yd
  have yu := tu D assign.1 y yd
  have ff := (assign.2 y yu).mp yd
  obtain ⟨H,hu,code⟩ := gh_pack_graph Z tu ru lu tl wl xl cl prod yu ff
  have hb : M.MemberSubset H B := by
    intro p ph
    obtain ⟨k,kw,v,_,pair,z,zx,_,vz⟩ := (code p).mp ph
    exact (bprod p).mpr ⟨k,kw,v,(eq z (tu X xu z zx)).mp zx v vz,pair⟩
  have hq' := gh_sliding_spill_quotient Z tr lim lev lz jq zb agree rq bq fq covers uniq hu hb
  exact gh_pack_unpack Z (rank.transitive_l tu xu) li tr jl wl xl cl prod ff code (ql H hq')

include Z in
set_option maxHeartbeats 1440000 in
/-- Collect the entire, unchanged assignment set one limit later. -/
theorem gh_sliding_spill_assignments
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (xu : M.mem X U) (rank : Vr_d U α X)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (assign : GhRelativeAssignments Z U w X D)
    (zi : M.mem ζ i) (ij : M.mem i j) (jb : M.mem j β)
    (li : M.IsLimitOrdinal i) (lj : M.IsLimitOrdinal j) (jl : Ja_d S j L) :
    M.mem X L ∧ M.mem D L := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  obtain ⟨G,ig⟩ := ja_value_exists_l S P₀ i
  have jg : Ja_d S i G := ⟨li.1,ig⟩
  have keep := hard
  obtain ⟨⟨_,_,_,_,seed,lev,_⟩,_⟩ := hard
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have tl := ja_transitive_l S P₀ tr jl.2
  have ib := lev.1.transitive j jb i ij
  obtain ⟨xg,all⟩ := gh_sliding_spill_rows Z real idx dc xr keep xu rank sw st assign zi ib li jg
  have gu := ja_mem_l S P₀ ib ig lev.2
  have gl := ja_mem_l S P₀ ij ig jl.2
  have xl := tl G gl X xg
  have wl := ja_ordinal_subset_l P₀ tr lj.1 jl.2 w
    (lj.1.transitive i ij w (li.1.transitive ζ zi w wz))
  exact ⟨xl,gh_pack_bounded_space Z tu gu lj tr jl wl xl gl assign all⟩

#print axioms gh_sliding_spill_rows
#print axioms gh_sliding_spill_assignments
end UltimateL.Intro.RankMarker
