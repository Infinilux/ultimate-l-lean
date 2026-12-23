import UltimateL_WoodinGHExitMeasure
import UltimateL_WoodinGHStableSequence
import YesMetaZFC.SetTheory.InnerModel.OD.Order

/-! A countably complete ultrafilter concentrates a varying choice among
OD reals. All selections are internal: take the least missing OD real
and stabilize its digits. No enumeration of OD reals is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1700000 in
theorem gh_constant_od_counterexample {w R κ V C Q : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) κ V) (cc : FilterZF.Cc_d w κ V)
    (cu : M.mem C V)
    (fail : ∀ i, M.mem i C → ∃ x, M.mem x R ∧ Od_d x ∧ Rd_entry_d i x Q) :
    ∃ x, M.mem x R ∧ Od_d x ∧ ∃ B, M.mem B V ∧ M.MemberSubset B C ∧
      ∀ i, M.mem i B → Rd_entry_d i x Q := by
  obtainₛ (point) F,ff,read := ⟪i ∈ C ↦ x ∈ R | x ∈ R ∧ Od_d(x) ∧ rd_entry0_sat_l(i,x,Q) ∧
    ∀ y ∈ R, Od_d(y) → rd_entry0_sat_l(i,y,Q) → x = y ∨ Od_lt_d(x,y)⟫ using J
  case total =>
    intro i ic
    obtainₛ D,d := ⟪x ∈ R | Od_d(x) ∧ rd_entry0_sat_l(i,x,Q)⟫ using J
    obtain ⟨y,yr,od,iy⟩ := fail i ic
    obtain ⟨x,xd,least⟩ := od_lt_least_l J Z (A := D) (fun a h => ((d a).mp h).2.1)
      ⟨y,(d y).mpr ⟨yr,od,iy⟩⟩
    obtain ⟨xr,ox,ix⟩ := (d x).mp xd
    exact ⟨x,xr,ox,ix,fun z zr oz iz => least z ((d z).mpr ⟨zr,oz,iz⟩)⟩
  case unique =>
    rintro _ _ x y ⟨xr,ox,ix,lx⟩ ⟨yr,oy,iy,ly⟩
    rcases lx y yr oy iy with eq|lt
    · exact eq
    rcases ly x xr ox ix with eq|gt
    · exact eq.symm
    exact (od_lt_irrefl_l J Z x (od_lt_trans_l J Z lt gt)).elim
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨B,x,bu,bc,constant⟩ := gh_stable_sequence Z real.1 dc ultra cc cu pool (F := F) (by
    intro d da
    obtain ⟨z,zr,dz⟩ := ff.2.2 d da
    exact ⟨z,dz,fn0_of_function_l K ((real.2 z).mp zr)⟩) ff.1.2
  obtain ⟨a,ab⟩ := ultra.2.1 B bu
  obtain ⟨_,xr,od,_⟩ := (read a x).mp (constant a ab)
  exact ⟨x,xr,od,B,bu,bc,fun j jb => ((read j x).mp (constant j jb)).2.2.2.1⟩

set_option maxHeartbeats 1600000 in
/-- There is one internally countable sample containing *all* OD reals.
Applied to the fine Martin measure, a missing OD real can be made
constant, contrary to fineness. -/
theorem gh_od_real_sample {w R : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) :
    ∃ S, M.MemberSubset S R ∧
      (∃ g, Fn0_d w S g ∧ M.IsSetSurjectiveOnto J g w S) ∧
      ∀ x, M.mem x R → Od_d x → M.mem x S := by
  obtain ⟨D,U,_,_,_,ultra,cc,fine,C,cu,count⟩ := gh_martin_od Z real ad dc
  obtainₛ W,un := ⟪C ∪ R⟫
  obtainₛ Q,_rel,q := ⟪S,x ∈ W | x ∉ S⟫ using J
  apply Classical.byContradiction
  intro no
  have fail S (sc : M.mem S C) : ∃ x, M.mem x R ∧ Od_d x ∧ Rd_entry_d S x Q := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨sr,sz⟩ := count S sc
    exact no ⟨S,sr,sz,fun x xr ox => Classical.byContradiction fun xs =>
      miss ⟨x,xr,ox,(q S x).mpr ⟨(un S).mpr (.inl sc),(un x).mpr (.inr xr),xs⟩⟩⟩
  obtain ⟨x,xr,_,B,bu,_,h⟩ := gh_constant_od_counterexample Z real dc ultra cc cu fail
  obtain ⟨A,au,hit⟩ := fine x xr
  obtain ⟨L,lu,lb,la⟩ := ultra.1.2.2.2 B A bu au
  obtain ⟨S,sl⟩ := ultra.2.1 L lu
  exact ((q S x).mp (h S (lb S sl))).2.2 (hit S (la S sl))

theorem gh_od_reals_countable {w R D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset D R) (od : ∀ x, M.mem x D → Od_d x) :
    M.CardinalLessOrEqual J D w := by
  obtain ⟨S,_,⟨g,gf,go⟩,hit⟩ := gh_od_real_sample Z real ad dc
  obtain ⟨G,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (real.1.isOrdinal K) (fn0_function_l K gf) go
  obtainₛ (point) F,ff,read := ⟪x ∈ D ↦ i ∈ w | rd_entry0_sat_l(x,i,G)⟫ using J
  case value =>
    intro x xd
    obtain ⟨i,iw,xi⟩ := inj.1.2.2 x (hit x (sub x xd) (od x xd))
    exact ⟨i,iw,xi,fun j xj => inj.1.1.2 x i j xi xj⟩
  exact ⟨F,ff,fun x y i xi yi => inj.2 x y i ((read x i).mp xi).2 ((read y i).mp yi).2⟩

#print axioms gh_constant_od_counterexample
#print axioms gh_od_real_sample
#print axioms gh_od_reals_countable
end UltimateL.Intro.RankMarker
