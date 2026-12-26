import ColumnZhuGTGFullSourceBit
import ColumnZhuOriginalWindowChosen
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

/-- Actual ground payoff set for the fixed OUTER continuation query,
with no dependence on later stationary filters. -/
theorem zhu_gtg_pointset {w R packet:M.Domain}(_real:Baire_d I w R):
    ∃D,M.MemberSubset D R∧∀u,M.mem u D↔M.mem u R∧ZhuStableContinuationQuery Z w packet u:=by
  let φ:UnarySchema 2:={code:=closedₛ[zhuStableContinuationQuery_m_freeClosed _ _ _ rfl rfl rfl]
    zhuStableContinuationQuery_m (.bound 1) (.bound 2) .newest}
  let ρ:Env M 2:=⟨fun i=>[w,packet].get i,fun _=>w⟩
  obtain ⟨D,sep⟩:=ZF.separation_exists_d Z φ ρ R
  have law u:φ.denote ρ u↔ZhuStableContinuationQuery Z w packet u:=by
    simp only [φ,schema_eval,zhuStableContinuationQuery_sat_l Z]
    rfl
  have eq u: M.mem u D↔M.mem u R∧ZhuStableContinuationQuery Z w packet u:=
    (sep u).trans (and_congr_right fun _=>law u)
  exact ⟨D,fun u h=>((eq u).mp h).1,eq⟩

/-- The same actual upper stable trace supplies both the full ground
and the native rank signs. The fixed ground pointset is therefore
literally the lower-window query on every ground real. -/
theorem zhu_gtg_window_pointset {w η B D packet:M.Domain}
    (real:Baire_d I w B)(dt:M.TransitiveSet D)
    (dn:Nonempty {x // M.mem x D})(DZ:(rt_model_l D dn).Models ZF)
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)
    (_pe:(orig.s 8).val=packet)
    (e:FullMap M E){X:E.Domain}
    (fullSign:∀u,ZhuStableContinuationQuery Z w packet u↔E.mem (e.map u) X)
    (rankSign:∀u:(rt_model_l D dn).Domain,
      ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔E.mem (e.map u.val) X):
    ∃Dpoint,M.MemberSubset Dpoint B∧
      (∀u,M.mem u B→(M.mem u Dpoint↔ZhuStableContinuationQuery Z w packet u))∧
      (∀u,M.mem u B→(M.mem u Dpoint↔E.mem (e.map u) X))∧
      ∀u:(rt_model_l D dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l D dn).Domain)
        (⟨w,orig.wo⟩:(rt_model_l D dn).Domain) u→
        (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔M.mem u.val Dpoint):=by
  obtain ⟨Dpoint,sub,read⟩:=zhu_gtg_pointset Z (packet:=packet) real
  have point u (ur:M.mem u B):M.mem u Dpoint↔ZhuStableContinuationQuery Z w packet u:=
    (read u).trans ⟨And.right,fun h=>⟨ur,h⟩⟩
  let N:=rt_model_l D dn
  let j:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a u=>⟨fun h=>⟨⟨u,dt _ a.property _ h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩⟩
  refine ⟨Dpoint,sub,point,fun u ur=>(point u ur).trans (fullSign u),fun u uf=>?_⟩
  have rf:Fn0_d w w u.val:=(image_fn0_weak_iff_l (ZF.modelsKP DZ) Z.1 j.map j.inj j.full).mp uf
  have ur:M.mem u.val B:=(real.2 u.val).mpr (fn0_function_l K rf)
  exact (rankSign u).trans ((fullSign u.val).symm.trans (point _ ur).symm)

#print axioms zhu_gtg_pointset
#print axioms zhu_gtg_window_pointset
end UltimateL.RouteCol
