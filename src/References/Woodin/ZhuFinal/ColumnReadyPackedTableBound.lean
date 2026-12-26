import ColumnReadyPackedBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1400000
set_predicate VpPackedRow / vp_packed_row_m (R A E w L H T idx z B V h) in M satisfies vp_packed_row_read :=
  ⟪∃p∈R,∃x∈R,∃v∈V,rd_triple0_sat_l(h,p,x,v)∧VpPackedBound(R,A,E,w,L,H,T,idx,z,B,p,x,v)⟫
theorem vp_packed_row_delta {n} (R A E w L H T idx z B V h : Term n) : 
    (vp_packed_row_m R A E w L H T idx z B V h).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (vp_packed_bound_delta ..))))
 
include Z in
theorem vp_ready_packed_table_bound {S₀ U β w R A E L H T idx z B V : M.Domain}
    (st : M.TransitiveSet S₀) (lim : M.IsLimitOrdinal β) (lev : Ja_d S₀ β U)
    (ru : M.mem R U) (au : M.mem A U) (eu : M.mem E U) (wu : M.mem w U) 
    (lu : M.mem L U) (hu : M.mem H U) (tu : M.mem T U) (iu : M.mem idx U)
    (zu : M.mem z U) (bu : M.mem B U) (vu : M.mem V U) :
    ∃G,M.mem G U∧∀p x v,M.mem p R→M.mem x R→M.mem v V→
      (VpConeRaw G p x v↔VpPackedBound R A E w L H T idx z B p x v) := by
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,q⟩ := rud.exists_l K .prod ru vu ru
  obtain ⟨P,pu,prod⟩ := rud.exists_l K .prod ru qu ru
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ vp_packed_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ vp_packed_row_delta .. }
  let ρ : Env M 11 := ⟨fun i=>[R,A,E,w,L,H,T,idx,z,B,V].get i,fun _=>V⟩
  obtain ⟨G,gu,read⟩ := plain_jensen_limit_separation Z lim st lev pu φ ρ
    (Fin.cases ru (Fin.cases au (Fin.cases eu (Fin.cases wu (Fin.cases lu (Fin.cases hu
      (Fin.cases tu (Fin.cases iu (Fin.cases zu (Fin.cases bu (Fin.cases vu (fun i=>i.elim0))))))))))))
  have row a : M.mem a G↔M.mem a P∧VpPackedRow R A E w L H T idx z B V a := by
    rw [read];simp only [schema_read,φ];rw [vp_packed_row_read Z.1];rfl
  refine ⟨G,gu,fun p x v pr xr vv=> ?_⟩
  constructor
  · rintro ⟨h,hg,t,txv,hpt⟩
    obtain ⟨_,p',_,x',_,v',_,tri,b⟩ := (row h).mp hg
    obtain ⟨t',t'xv',hp't'⟩ := tri
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hpt hp't'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M txv t'xv'
    exact b
  · intro b
    obtain ⟨t,txv⟩ := I.total x v
    obtain ⟨h,hpt⟩ := I.total p t
    have tq := (q t).mpr ⟨x,v,xr,vv,txv⟩
    exact ⟨h,(row h).mpr ⟨(prod h).mpr ⟨p,t,pr,tq,hpt⟩,p,pr,x,xr,v,vv,⟨t,txv,hpt⟩,b⟩,t,txv,hpt⟩

#print axioms vp_ready_packed_table_bound
end UltimateL.RouteCol
