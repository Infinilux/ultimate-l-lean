import UltimateL_WoodinGHNormDecoderPowerBasis
import UltimateL_WoodinGHNormNativeRankCut

/-! A failed same-object rank certificate does not merely signal that
the carriers differ. The first bad row gives an actual new set whose
rank in the original ambient ZF universe is exactly its row index.
At every smaller rank *all* objects of the new carrier still belong to
the old one, and the row itself computes the true relative V_i in the
entire larger carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1400000

private set_predicate MissingRow / missingRow_m (T W B F i) in M :=
  ⟪∃ Y ∈ B, rd_entry0_sat_l(i,Y,F) ∧ ∃ u ∈ W, u ⊆ Y ∧ ¬u ∈ T⟫

include Z in
theorem gh_norm_prefix_rank {T W a X B F i Y : M.Domain} (tr : M.TransitiveSet T)
    (tw : M.MemberSubset T W) (rud : Rd_closed_d W)
    (xt : M.mem X T) (bt : M.mem B T) (ft : M.mem F T)
    (cert : ∀ u, M.mem u T → Vc_d a X B F u) (iy : Rd_entry_d i Y F)
    (whole : ∀ j, M.mem j i → ∀ C, Rd_entry_d j C F → ∀ u, M.mem u W → M.MemberSubset u C → M.mem u T) :
    Vr_d W i Y := by
  have base := cert X xt
  have fn := base.2.1
  have ia := (fn.bound_l iy).1
  have oi := base.1.mem ia
  have sub := base.1.transitive.memberSubset ia
  obtainₛ G,cut := ⟪F ↾ i⟫ using J
  have iw := tw i ((rd_entry_transitive_l tr ft iy).1)
  have gw := gh_restriction_stays Z (tw F ft) iw cut rud
  have fg := cut.isSetFunctionFromTo (fn0_function_l K fn) sub
  have liftStep {j A : M.Domain} (ji : M.MemberSubset j i) (at' : M.mem A T)
      (old : ∀ u, M.mem u T → Vc_step_d j B F A u) :
      ∀ u, M.mem u W → Vc_step_d j B G A u := by
    intro u uw
    constructor
    · intro uA
      obtain ⟨k,kj,C,cb,kc,uc⟩ := (old u (tr A at' u uA)).mp uA
      exact ⟨k,kj,C,cb,(cut.2 k C).mpr ⟨ji k kj,kc⟩,uc⟩
    · rintro ⟨k,kj,C,cb,kc,uc⟩
      have prev := ((cut.2 k C).mp kc).2
      exact (old u (whole k (ji k kj) C prev u uw uc)).mpr ⟨k,kj,C,cb,prev,uc⟩
  refine ⟨B,G,tw B bt,gw,fun u uw=>⟨oi,fn0_of_function_l K fg,?_,?_⟩⟩
  · intro j ji C cb jc
    have prev := ((cut.2 j C).mp jc).2
    exact liftStep (oi.transitive.memberSubset ji) (tr B bt C cb)
      (fun z zt=>(cert z zt).2.2.1 j (sub j ji) C cb prev) u uw
  · exact liftStep (fun _=>id) (tr B bt Y (fn.bound_l iy).2)
      (fun z zt=>(cert z zt).2.2.1 i ia Y (fn.bound_l iy).2 iy) u uw

structure GhNormRankTear (T W a F i Y u : M.Domain) : Prop where
  index : M.mem i a
  row : Rd_entry_d i Y F
  inside : M.mem u W
  outside : ¬ M.mem u T
  subset : M.MemberSubset u Y
  native : Vr_d W i Y
  originalRank : Rk_d J u i
  lower : ∀ z, M.mem z W → ∀ j, Rk_d J z j → M.mem j i → M.mem z T

theorem gh_norm_first_missing_rank {T W a X B F : M.Domain} (tr : M.TransitiveSet T) (wtr : M.TransitiveSet W)
    (tw : M.MemberSubset T W) (rud : Rd_closed_d W)
    (xt : M.mem X T) (bt : M.mem B T) (ft : M.mem F T)
    (cert : ∀ u, M.mem u T → Vc_d a X B F u)
    (fail : ¬∀ u, M.mem u W → Vc_d a X B F u) :
    ∃ i Y u, GhNormRankTear Z T W a F i Y u := by
  have base := cert X xt
  obtainₛ D,whereAt := ⟪i ∈ a | MissingRow(T,W,B,F,i)⟫
  have bad : ∃ j, M.mem j D := by
    apply Classical.byContradiction
    intro no
    apply fail
    exact (gh_norm_native_rank_power_iff tr xt bt cert).mpr fun u uw i ia Y yb iy sub=>
      Classical.byContradiction fun ut=>no ⟨i,(whereAt i).mpr ⟨ia,Y,yb,iy,u,uw,sub,ut⟩⟩
  obtain ⟨i,idD,first⟩ := KP.mem_minimal_exists_d K bad
  obtain ⟨ia,Y,yb,iy,u,uw,sub,ut⟩ := (whereAt i).mp idD
  have whole j (ji : M.mem j i) C (jc : Rd_entry_d j C F) y (yw : M.mem y W)
      (subY : M.MemberSubset y C) : M.mem y T := Classical.byContradiction fun no=>
    first j ((whereAt j).mpr ⟨base.1.transitive i ia j ji,C,(base.2.1.bound_l jc).2,jc,y,yw,subY,no⟩) ji
  have Yt := tr B bt Y yb
  have native := gh_norm_prefix_rank Z tr tw rud xt bt ft cert iy whole
  have oi := base.1.mem ia
  obtain ⟨V,outer⟩ := ZF.v_exists_l J Z oi
  have cut := gh_norm_native_rank_cut Z wtr (tw Y Yt) native outer
  have bounded : M.MemberSubset u V := fun v vu=>(cut v (tw v (tr Y Yt v (sub v vu)))).mp (sub v vu)
  have beyond : ¬M.mem u V := fun h=>ut (tr Y Yt u ((cut u uw).mpr h))
  have exactRank : Rk_d J u i := by
    refine ⟨V,outer,bounded,fun j L jl low=>?_⟩
    rcases KP.ordinal_trichotomy_l K oi (v_ordinal_l J jl) with eq|ij|ji
    · exact eq ▸ fun _=>id
    · exact (v_ordinal_l J jl).transitive.memberSubset ij
    · exact (beyond ((ZF.v_unfold_l J Z outer u).mpr ⟨j,L,ji,jl,low⟩)).elim
  exact ⟨i,Y,u,ia,iy,uw,ut,sub,native,exactRank,fun z zw j rank ji=>
    tr Y Yt z ((cut z zw).mpr ((ZF.rk_mem_l J Z rank outer).mpr ji))⟩

#print axioms gh_norm_prefix_rank
#print axioms gh_norm_first_missing_rank
end UltimateL.Intro.RankMarker
