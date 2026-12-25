import UltimateL_WoodinGHSlidingSpillAssignments
import UltimateL_WoodinGHSlidingSpillFrame
import UltimateL_WoodinGHSlidingWideExact
import UltimateL_WoodinGHNestedChange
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
set_option maxHeartbeats 2250000 in
/-- True low decoder, with the original q, space, assignment set and
all uniqueness clauses. A proper such level cannot itself be Ready,
even if one tries any other real-set seed at exactly that height. -/
theorem gh_sliding_spill_gap
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (zi : M.mem ζ i) (ij : M.mem i j) (jb : M.mem j β)
    (li : M.IsLimitOrdinal i) (lj : M.IsLimitOrdinal j) (jl : Ja_d S j L) :
    M.mem q ζ ∧ M.mem X L ∧ M.mem D L ∧ GhCutFrame Z L w q x α X D ∧
      GhFixedHit (M:=M) L q x ∧ GhNativeRootDecoder (M:=M) L x decode ∧
      ∀ B T V, M.MemberSubset B R → Seed (M:=M) B R T → Ja_d T j V →
        ∀ tv : M.mem T V, ¬ GhReadyAt (M:=M) T V tv := by
  obtain ⟨κ,C,wk,reg,kz,jc⟩ := gh_sliding_spill_regular Z real idx dc ad xr hard
  have old := frame
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,rank,_,_,_,_,assign,_⟩ := old
  obtain ⟨xl,dl⟩ :=
    gh_sliding_spill_assignments Z real idx dc xr hard xu rank sw st assign zi ij jb li lj jl
  obtain ⟨⟨_,_,_,ar,seed,lev,⟨su,ready⟩,_,first,_⟩,_⟩ := hard
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have tl := ja_transitive_l S P₀ tr jl.2
  have lim := (gh_native_jensen_ready_height Z lev tu su ready).1
  have lu := ja_mono_l S P₀ (lev.1.transitive j jb) jl.2 lev.2
  have zj := lj.1.transitive i ij ζ zi
  have kj : M.MemberSubset κ j := fun y yk => lj.1.transitive ζ zj y (kz y yk)
  have cl := ja_mono_l S P₀ kj jc.2 jl.2
  obtain ⟨qk,fr,hit⟩ := gh_sliding_spill_frame Z real wk reg ar seed jc cl tu
    (plain_jensen_limit_rud Z lim lev) lu lj jl frame sw st xl dl
  have wl := ja_ordinal_subset_l P₀ tr jl.1 jl.2 w (kj w wk)
  have root := (gh_fixed_hit_exists Z tl (plain_jensen_limit_rud Z lj jl) real.1 wl).mpr ⟨q,hit⟩
  refine ⟨kz q qk,xl,dl,fr,hit,root,?_⟩
  intro B T V _ seed' jv tv good
  exact first.2 j jb ⟨L,jl,tl,gh_nested_seed_change Z real seed' jv tv good ar seed jl,root⟩

include Z in
theorem gh_spill_plus_omega
    (hw : M.IsOmega w) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (wb : M.mem w β) (ab : M.mem a β) :
    ∃ i, M.IsOrdinalAddition J i a w ∧ M.mem a i ∧ M.mem i β ∧ M.IsLimitOrdinal i := by
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtain ⟨i,add,_⟩ := ZF.ordinalAddition_existsUnique Z J a (hw.isOrdinal K)
  have ai := (ZF.ordinalAddition_mem_iff Z J (hw.isOrdinal K) add).mpr
    (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z J empty).mpr rfl⟩)
  have li := (ZF.ordinalAddition_isNormalOrdinalFunction Z J (lev.1.mem ab)).limit_value
    (hw.isLimitOrdinal K) add
  exact ⟨i,add,ai,gh_sliding_ready_add Z tr lev su ready ab wb add,li⟩

include Z in
set_option maxHeartbeats 1950000 in
/-- A concrete bound independent of the original code and its
certificates. In the ω+2 case they are all available by ζ+ω+ω, but
the gap in readiness extends from that point all the way up to β. -/
theorem gh_sliding_spill_low
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ i j, M.IsOrdinalAddition J i ζ w ∧ M.IsOrdinalAddition J j i w ∧
      M.mem ζ i ∧ M.mem i j ∧ M.mem j β ∧ M.IsLimitOrdinal i ∧ M.IsLimitOrdinal j ∧
      M.mem q ζ ∧ ∀ k, M.MemberSubset j k → M.mem k β → M.IsLimitOrdinal k →
        (∀ L, Ja_d S k L → M.mem X L ∧ M.mem D L ∧ GhCutFrame Z L w q x α X D ∧
          GhFixedHit (M:=M) L q x ∧ GhNativeRootDecoder (M:=M) L x decode) ∧
        ∀ B T V, M.MemberSubset B R → Seed (M:=M) B R T → Ja_d T k V →
          ∀ tv : M.mem T V, ¬ GhReadyAt (M:=M) T V tv := by
  have h := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := h
  have tr := seed.transitive
  have wb := lev.1.transitive ζ zb w (gh_sliding_hard_uncountable Z real idx xr hard)
  obtain ⟨i,ai,zi,ib,li⟩ := gh_spill_plus_omega Z real.1 tr lev su ready wb zb
  obtain ⟨j,aj,ij,jb,lj⟩ := gh_spill_plus_omega Z real.1 tr lev su ready wb ib
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ j
  have qz := (gh_sliding_spill_gap Z real idx dc ad xr hard frame sw st zi ij jb li lj
    (show Ja_d S j C from ⟨lj.1,jc⟩)).1
  refine ⟨i,j,ai,aj,zi,ij,jb,li,lj,qz,?_⟩
  intro k jk kb lk
  have low L (jl : Ja_d S k L) :=
    gh_sliding_spill_gap Z real idx dc ad xr hard frame sw st zi (jk i ij) kb li lk jl
  obtain ⟨V,jv⟩ := ja_value_exists_l S P₀ k
  refine ⟨?_,(low V ⟨lk.1,jv⟩).2.2.2.2.2.2⟩
  intro L jl
  obtain ⟨_,xl,dl,fr,hit,root,_⟩ := low L jl
  exact ⟨xl,dl,fr,hit,root⟩

#print axioms gh_sliding_spill_gap
#print axioms gh_sliding_spill_low
end UltimateL.Intro.RankMarker
