import ColumnReadyPowerObject
import ColumnReadyOrdinalRelationUniversal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

set_predicate VpReadyOrdCmp / vp_ready_ord_cmp_m (R κ F z) in M satisfies vp_ready_ord_cmp_read :=
  ⟪∃x∈R,∃y∈R,kpair0_sat_l(z,x,y)∧∃a∈κ,∃b∈κ,
       rd_entry0_sat_l(x,a,F)∧rd_entry0_sat_l(y,b,F)∧a∈b⟫
theorem vp_ready_ord_cmp_delta {n} (R κ F z : Term n) :
    (vp_ready_ord_cmp_m R κ F z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))

theorem vp_ready_ordinal_power {w R A S U β κ F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kU : M.mem κ U) (fU : M.mem F U) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo I F R κ) (fo : M.IsSetSurjectiveOnto I F R κ) :
    ∃P G,M.mem P U∧M.mem G U∧M.IsPowerSetOf P κ∧M.IsSetFunctionFromTo I G R P∧
      M.IsSetSurjectiveOnto I G R P := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qU,prod⟩ := rud.exists_l K .prod rU rU rU
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ vp_ready_ord_cmp_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ vp_ready_ord_cmp_delta .. }
  let ρ : Env M 3 := ⟨fun i=>[R,κ,F].get i,fun _=>R⟩
  obtain ⟨C,cU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qU φ ρ
    (Fin.cases rU (Fin.cases kU (Fin.cases fU (fun i=>i.elim0))))
  have row z : M.mem z C↔M.mem z Q∧VpReadyOrdCmp R κ F z := by
    rw [law];simp only [schema_read,φ];rw [vp_ready_ord_cmp_read Z.1];rfl
  have cmp x y (xr : M.mem x R) (yr : M.mem y R) :
      Rd_entry_d x y C↔GhRankLt (M:=M) κ F x y := by
    constructor
    · rintro ⟨z,xy,zc⟩
      obtain ⟨_,x',_,y',_,xy',a,ak,b,bk,xa,yb,ab⟩ := (row z).mp zc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy xy'
      exact ⟨a,ak,xa,b,bk,yb,ab⟩
    · rintro ⟨a,ak,xa,b,bk,yb,ab⟩
      obtain ⟨z,xy⟩ := I.total x y
      exact ⟨z,xy,(row z).mpr ⟨(prod z).mpr ⟨x,y,xr,yr,xy⟩,x,xr,y,yr,xy,a,ak,b,bk,xa,yb,ab⟩⟩
  have same x y i j h k (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j F)
      (xh : Rd_entry_d x h F) (yk : Rd_entry_d y k F) : i=j↔h=k := by
    obtain rfl := fn.1.2 _ _ _ xi xh
    obtain rfl := fn.1.2 _ _ _ yj yk
    exact Iff.rfl
  obtain ⟨f,g,V,a,fu,gu,vu,ar,_,cover⟩ :=
    vp_ready_fiber_universal Z real ad seed lim lev su ready kU fU cU fn fo ord fn fo same cmp
  exact vp_ready_power_from_fibers Z real seed lim lev su ready kU fU fu gu vu ar cover

theorem vp_ready_ordinal_square_power {w R A S U β κ F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kU : M.mem κ U) (fU : M.mem F U) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo I F R κ) (fo : M.IsSetSurjectiveOnto I F R κ) :
    ∃D P G,M.mem D U∧M.mem P U∧M.mem G U∧M.IsCartesianProduct I D κ κ∧M.IsPowerSetOf P D∧
      M.IsSetFunctionFromTo I G R P∧M.IsSetSurjectiveOnto I G R P := by
  obtain ⟨D,H,f,g,V,a,dU,hU,fu,gu,vu,ar,prod,_,cover⟩ :=
    vp_ready_ordinal_relation_universal Z real ad seed lim lev su ready kU fU ord fn fo
  obtain ⟨P,G,pU,gU,pp,gf,go⟩ :=
    vp_ready_power_from_fibers Z real seed lim lev su ready dU hU fu gu vu ar cover
  exact ⟨D,P,G,dU,pU,gU,prod,pp,gf,go⟩

#print axioms vp_ready_ordinal_power
#print axioms vp_ready_ordinal_square_power
end UltimateL.RouteCol

