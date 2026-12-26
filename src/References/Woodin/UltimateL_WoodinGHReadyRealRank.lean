import UltimateL_WoodinGHReadyRealTable
import UltimateL_WoodinGHExitDegreeLength

/-! Every real in the cone table gets its actual Wadge rank. The
ambient norm is full, not a partial real relation; only its boolean
comparison, not its graph of ordinal values, need be in the level. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhTabRow / ghTabRow_m (R U c A) in M :=
  ⟪∀ x ∈ R, rd_entry0_sat_l(c,x,U) ↔ x ∈ A⟫

set_option maxHeartbeats 1300000 in
theorem gh_ready_real_rank {w R P α H B δ U C : M.Domain}
    (rw : RankedWadge (D:=M) w R P α H) (hb : Rd_entry_d B δ H)
    (tab : GhReadyRealTable (M:=M) w R B U C) :
    ∃ η F, M.IsOrdinal η ∧ M.mem δ η ∧ M.IsSetFunctionFromTo J F R η ∧
      M.IsSetSurjectiveOnto J F R η ∧
      ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y) := by
  obtain ⟨pow,oa,fn,onto,compare⟩ := rw
  obtain ⟨bp,da⟩ := fn.bound_l hb
  obtain ⟨η,oe,succ⟩ := KP.ordinal_successor_l K (oa.mem da)
  obtainₛ (point) F,ff,read := ⟪c ∈ R ↦ j ∈ η |
    ∃ A ∈ P, GhTabRow(R,U,c,A) ∧ rd_entry0_sat_l(A,j,H)⟫ using J
  case value =>
    intro c cr
    obtainₛ A,a := ⟪x ∈ R | rd_entry0_sat_l(c,x,U)⟫
    have ar : M.MemberSubset A R := fun x h => ((a x).mp h).1
    have row : GhTabRow R U c A := fun x xr => ((a x).trans (and_iff_right xr)).symm
    have ap := (pow A).mpr ar
    obtain ⟨j,ja,aj⟩ := fn.2.1 A ap
    have jη : M.mem j η := by
      rcases oa.compare_eq_l Z.1 ja da with rfl|jd|dj
      · exact succ.predecessor_mem
      · exact (succ j).mpr (.inl jd)
      · exact (tab.2.1 c A cr ar row ((compare B bp A ap δ da j ja hb aj).mpr dj)).elim
    refine ⟨j,jη,⟨A,ap,row,aj⟩,?_⟩
    rintro k ⟨D,dp,h,dk⟩
    have eq : A = D := Z.1.eq_of_same_members A D fun x => (a x).trans
      ⟨fun z => (h x z.1).mp z.2,fun z => ⟨(pow D).mp dp x z,(h x ((pow D).mp dp x z)).mpr z⟩⟩
    exact (fn0_function_l K fn).1.2 A j k aj (eq.symm ▸ dk)
  refine ⟨η,F,oe,succ.predecessor_mem,ff,?_,?_⟩
  · intro j je
    have witness : ∃ A, M.mem A P ∧ Rd_entry_d A j H ∧ (WadgeStrict (D:=M) w R A B ∨ A=B) := by
      rcases (succ j).mp je with jd|eq
      · have ja := oa.transitive _ da _ jd
        obtain ⟨A,ap,aj⟩ := onto j ja
        exact ⟨A,ap,aj,.inl ((compare A ap B bp j ja δ da aj hb).mpr jd)⟩
      · obtain rfl := Z.1.eq_of_same_members _ _ eq
        exact ⟨B,bp,hb,.inr rfl⟩
    obtain ⟨A,ap,aj,h⟩ := witness
    obtain ⟨c,cr,row⟩ := tab.1 A ((pow A).mp ap) h
    exact ⟨c,cr,(read c j).mpr ⟨cr,A,ap,row,aj⟩⟩
  · intro x y xr yr
    obtain ⟨i,ie,xi⟩ := ff.2.2 x xr
    obtain ⟨j,je,yj⟩ := ff.2.2 y yr
    obtain ⟨_,A,ap,a,ai⟩ := (read x i).mp xi
    obtain ⟨_,D,dp,d,dj⟩ := (read y j).mp yj
    refine (tab.2.2 x y A D xr yr ((pow A).mp ap) ((pow D).mp dp) a d).trans
      ((compare A ap D dp i (fn.bound_l ai).2 j (fn.bound_l dj).2 ai dj).trans ?_)
    refine ⟨fun ij => ⟨i,ie,xi,j,je,yj,ij⟩,?_⟩
    rintro ⟨l,_,xl,k,_,yk,lk⟩
    exact ff.1.2 x l i xl xi ▸ ff.1.2 y k j yk yj ▸ lk

#print axioms gh_ready_real_rank
end UltimateL.Intro.RankMarker
