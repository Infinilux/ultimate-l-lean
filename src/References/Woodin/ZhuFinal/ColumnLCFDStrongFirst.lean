import ColumnLCFDStrongS2OD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCStrongFirstPoint / lcStrongFirstPoint_m (D H κ h eη e i) in M using C,Z,I,Z.1 :=
  ⟪∃a∈κ,∃proxy val η,LCProxyPriorClock(H,i,a,proxy)∧a∈proxy∧
    rd_entry0_sat_l(a,val,h)∧LCProxyEtaRank(D,proxy,eη,η)∧val∈η∧
    ∀α∈η,∃r,LCSelectedFibreMember(D,proxy,e,α,r)⟫

set_predicate LCStrongFirstSet / lcStrongFirstSet_m (D H len κ h eη e S1) in M using C,Z,I,Z.1 :=
  ⟪∀i,i∈S1↔i∈len∧LCStrongFirstPoint(D,H,κ,h,eη,e,i)⟫

theorem strong_first_exists (D H len κ h eη e:M.Domain):
    ∃S1,LCStrongFirstSet C D H len κ h eη e S1:=by
  obtainₛ S1,sr:=⟪i∈len | LCStrongFirstPoint(D,H,κ,h,eη,e,i)⟫
  exact ⟨S1,sr⟩

include C in
theorem strong_first_point_read {φ:UnarySchema 3} {Pack θ R w Ar J D h eη e i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i):
    LCStrongFirstPoint C D T.H T.κ h eη e i↔
      M.mem s.a s.c∧∃val η,Rd_entry_d s.a val h∧LCProxyEtaRank C D s.c eη η∧M.mem val η∧
        ∀α,M.mem α η→∃r,LCSelectedFibreMember C D s.c e α r:=by
  refine ⟨?_,fun ⟨ac,val,η,hv,er,ve,cover⟩=>⟨s.a,s.aκ,s.c,val,η,
    (proxy_prior_stage C T ii s s.aθ).mpr ⟨rfl,rfl⟩,ac,hv,er,ve,cover⟩⟩
  rintro ⟨a,ak,c,val,η,prior,ac,hv,er,ve,cover⟩
  have at':M.mem a θ:=T.oθ.transitive T.κ T.kθ a ak
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T ii s at').mp prior
  exact ⟨ac,val,η,hv,er,ve,cover⟩

variable {M:Structure.{0}} (V:M.Models ZF)
local_alias "K2" => ZF.modelsKP V
local_alias "I2" => kp_pair_l K2

theorem local_strong_first_od {S w R x d q p:M.Domain}
    (real:Baire_d I2 w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H len κ h eη e:(hb_model_l V q).Domain}
    (od:∀i:Fin 7,Ob_d p ([D,H,len,κ,h,eη,e].get i).val):
    ∃S1:(hb_model_l V q).Domain,LCStrongFirstSet (hb_model_zfc_l V q) D H len κ h eη e S1∧Ob_d p S1.val:=by
  let L:=hb_model_l V q
  let W:=hb_model_zf_l V q
  let C:=hb_model_zfc_l V q
  obtain ⟨S1,sr⟩:=strong_first_exists C D H len κ h eη e
  let ψ:UnarySchema 7:=⟨closedₛ lcStrongFirstSet_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let env:Env L 7:=⟨fun i=>[D,H,len,κ,h,eη,e].get i,fun _=>D⟩
  refine ⟨S1,sr,?_⟩
  apply vp_hod_unique_od V real ord xr deg pair so do' ψ env od S1
  intro S1'
  have sat:ψ.denote env S1'↔LCStrongFirstSet C D H len κ h eη e S1':=by
    simp only [ψ,schema_eval,lcStrongFirstSet_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (sr i).symm,fun eq=>eq.symm ▸ sr⟩

#print axioms strong_first_exists
#print axioms strong_first_point_read
#print axioms local_strong_first_od
end UltimateL.RouteCol.LCFD
