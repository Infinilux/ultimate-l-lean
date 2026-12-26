import UltimateL_WoodinGHReadyDecoderSupport
import UltimateL_WoodinGHReadyPersistentFailure
import UltimateL_WoodinGHReadyLeastGraph
import UltimateL_WoodinGHFiniteModulus

/-! For a regular cut, a single top positive test for each OD real
gives *every* sufficiently high ready sublevel simultaneously. No claim
that the top level itself is ready, or that ready sublevels are cofinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}


include Z in
theorem gh_root_on_ready_tail {w x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (trS : M.TransitiveSet S) (ju : Ja_d (M:=M) S κ U)
    (ow : M.IsOmega w) (wu : M.mem w U) (h : GhNativeRootDecoder (M:=M) U x decode) :
    ∃ a, M.mem a κ ∧ ∀ b, M.mem b κ → M.MemberSubset a b →
      ∀ T, Ja_d (M:=M) S b T → M.TransitiveSet T →
        ∀ st : M.mem S T, GhReadyAt (M:=M) S T st → GhRootAt (M:=M) S x b := by
  obtain ⟨a,ak,L,_,jl,_,_,_,save⟩ := gh_native_root_support Z lim trS ju ow wu h
  refine ⟨a,ak,fun b bk ab T jt tr st ready => ?_⟩
  have lt := ja_mono_l S (ZF.models_kpi_l Z) ab jl.2 jt.2
  have tu := ja_mono_l S (ZF.models_kpi_l Z) (lim.1.transitive b bk) jt.2 ju.2
  have rt := plain_jensen_limit_rud Z (gh_native_jensen_ready_height Z jt tr st ready).1 jt
  exact ⟨T,jt,tr,⟨st,ready⟩,(save T lt tu tr rt).2⟩

set_option maxHeartbeats 1800000 in
theorem gh_common_on_ready_tail {w R : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ) (lim : M.IsLimitOrdinal κ)
    (trS : M.TransitiveSet S) (ju : Ja_d (M:=M) S κ U)
    (wu : M.mem w U)
    (top : ∀ x, M.mem x R → Od_d x → GhNativeRootDecoder (M:=M) U x decode) :
    ∃ a, M.mem a κ ∧ ∀ b, M.mem b κ → M.MemberSubset a b →
      ∀ T, Ja_d (M:=M) S b T → M.TransitiveSet T →
        ∀ st : M.mem S T, GhReadyAt (M:=M) S T st → GhCommonRoot (M:=M) R S b := by
  have ok := reg.isCardinal.1
  obtain ⟨l,_,digits,od,_⟩ := gh_od_clocks Z real.1
  obtain ⟨a,ak,anchor⟩ := gh_root_on_ready_tail Z lim trS ju real.1 wu
    (top l ((real.2 l).mpr digits.1) od)
  obtainₛ O,o := ⟪x ∈ R | Od_d(x)⟫
  have small := gh_od_reals_countable Z real ad dc (D := O)
    (fun x h => ((o x).mp h).1) (fun x h => ((o x).mp h).2)
  obtain ⟨P,p⟩ := gh_real_root_relation Z R κ S
  obtainₛ W,un := ⟪O ∪ κ⟫
  obtainₛ Q,_rel,q := ⟪x,i ∈ W | ∀ b ∈ κ, i ∈ b →
    rd_entry0_sat_l(l,b,P) → rd_entry0_sat_l(x,b,P)⟫ using J
  have total x (xo : M.mem x O) : ∃ i, M.mem i κ ∧ Rd_entry_d x i Q := by
    obtain ⟨xr,ox⟩ := (o x).mp xo
    obtain ⟨i,ik,keep⟩ := gh_root_on_ready_tail Z lim trS ju real.1 wu (top x xr ox)
    refine ⟨i,ik,(q x i).mpr ⟨(un x).mpr (.inl xo),(un i).mpr (.inr ik),?_⟩⟩
    intro b bk ib lb
    obtain ⟨T,jt,tr,⟨st,ready⟩,_⟩ := ((p l b).mp lb).2.2
    exact (p x b).mpr ⟨xr,bk,keep b bk ((ok.mem bk).transitive i ib) T jt tr st ready⟩
  obtain ⟨F,ff,pick⟩ := gh_play_choice Z ok ⟨w,wk⟩ O total
  obtain ⟨z,zk,bound⟩ := gh_small_assignment_bound Z reg wk small ff
  obtain ⟨m,mk,am,zm⟩ := gh_max_nat Z ok ak zk
  refine ⟨m,mk,fun b bk mb T jt tr st ready x xr ox => ?_⟩
  have lb := (p l b).mpr ⟨(real.2 l).mpr digits.1,bk,
    anchor b bk (fun i ia => mb i (am i ia)) T jt tr st ready⟩
  have xo := (o x).mpr ⟨xr,ox⟩
  obtain ⟨i,_,xi⟩ := ff.2.1 x xo
  exact ((p x b).mp (((q x i).mp (pick x xo i xi)).2.2 b bk (mb i (zm i (bound x i xi))) lb)).2.2

theorem gh_common_below_of_top {w R : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ) (lim : M.IsLimitOrdinal κ)
    (trS : M.TransitiveSet S) (ju : Ja_d (M:=M) S κ U) (wu : M.mem w U)
    (top : ∀ x, M.mem x R → Od_d x → GhNativeRootDecoder (M:=M) U x decode)
    (cof : ∀ a, M.mem a κ → ∃ b T, M.mem b κ ∧ M.MemberSubset a b ∧
      Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧ ∃ st : M.mem S T, GhReadyAt (M:=M) S T st) :
    ∃ b, M.mem b κ ∧ GhCommonRoot (M:=M) R S b := by
  obtain ⟨a,ak,h⟩ := gh_common_on_ready_tail Z real ad dc reg wk lim trS ju wu top
  obtain ⟨b,T,bk,ab,jt,tr,st,ready⟩ := cof a ak
  exact ⟨b,bk,h b bk ab T jt tr st ready⟩

#print axioms gh_root_on_ready_tail
#print axioms gh_common_on_ready_tail
#print axioms gh_common_below_of_top
end UltimateL.Intro.RankMarker
