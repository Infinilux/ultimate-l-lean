import UBDerivedFiniteDense
import UBScaleNamePool
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_bounded_check_pool {w κ μ Q b D : M.Domain}
    (hw : M.IsOmega w) (sl : M.IsStrongLimitCardinal J κ)
    (inf : M.IsInfiniteCardinal J w μ) (low : M.mem μ κ)
    (qsize : M.CardinalLessOrEqual J Q μ) (dsize : M.CardinalLessOrEqual J D μ)
    (bp : M.mem b Q) :
    ∃ W ν,Ck_pool_d Q b D W ∧ M.mem ν κ ∧ M.CardinalLessOrEqual J W ν := by
  obtain ⟨a,ck,_,_⟩:=zf_check_l M Z bp D
  obtain ⟨S,sd⟩:=entry_domain_l M Z a
  have checks s : M.mem s S↔∃ d,M.mem d D∧Check_d M b d s := by
    apply (sd s).trans
    constructor
    · rintro ⟨p,v,vs,vA⟩
      obtain ⟨d,t,hd,ct,pair⟩:=(check_mem_l M Z.1 (check_ind_l M Z) ck v).mp vA
      obtain ⟨eq,_⟩:=kpair_injective_l M vs pair
      exact ⟨d,hd,eq.symm ▸ ct⟩
    · rintro ⟨d,hd,ct⟩
      obtain ⟨v,pair⟩:=J.total s b
      exact ⟨b,v,pair,(check_mem_l M Z.1 (check_ind_l M Z) ck v).mpr ⟨d,s,hd,ct,pair⟩⟩
  obtainₛ (point) f,ff,fr:=⟪s ∈ S ↦ d ∈ D | Check_d(b,d,s)⟫ using J
  case value =>
    intro s ss
    obtain ⟨d,dd,cs⟩:=(checks s).mp ss
    exact ⟨d,dd,cs,fun u cu=>check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair K) b d u s cs cu⟩
  have fi : M.IsSetInjectionFromTo J f S D:=⟨ff,fun a b' i ai bi=>
    check_unique_l M Z.1 (check_ind_l M Z) b i a b' ((fr a i).mp ai).2 ((fr b' i).mp bi).2⟩
  obtain ⟨g,gi⟩:=dsize
  have ssz:=ZF.exists_compositionInjection Z J fi gi
  obtain ⟨C,prod⟩:=ZF.exists_cartesianProduct Z J S Q
  have csz:=ZF.infinite_product_l J Z hw inf ssz qsize prod
  obtain ⟨W,pow⟩:=ZF.exists_powerSet Z C
  have pool:Ck_pool_d Q b D W:=fun t=>(pow t).trans ⟨fun sub v hv=>by
    obtain ⟨s,ss,p,pp,pair⟩:=(prod v).mp (sub v hv)
    obtain ⟨d,dd,cs⟩:=(checks s).mp ss
    exact ⟨s,p,d,pair,pp,dd,cs⟩,fun bd v hv=>by
    obtain ⟨s,p,d,pair,pp,dd,cs⟩:=bd v hv
    exact (prod v).mpr ⟨s,(checks s).mpr ⟨d,dd,cs⟩,p,pp,pair⟩⟩
  obtain ⟨ν,vκ,bnd⟩:=ZF.strong_power_bound_l J Z sl low csz pow
  exact ⟨W,ν,pool,vκ,bnd⟩

#print axioms vp_bounded_check_pool
end UltimateL.HODSeat.RelativeDegree.Vopenka
