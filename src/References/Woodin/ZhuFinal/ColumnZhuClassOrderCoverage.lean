import ColumnZhuActualBadPack
import ColumnZhuJointTraceCondition
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KE" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- Coverage includes all prior ordinal positions of any certified
root, even when the whole ordering is not internally countable. -/
set_predicate ZhuOrderCoverage / zhuOrderCoverage_m (w NP one C F T cr cd y) in M using Z,J,Z.1 :=
  ⟪(∀r,Fn0_d(w,w,r)→∃a,ZhuGlobalCertRank(w,NP,one,C,F,T,cr,cd,y,r,a))∧
    (∀r a,ZhuGlobalCertRank(w,NP,one,C,F,T,cr,cd,y,r,a)→
      ∀b∈a,∃s,ZhuGlobalCertRank(w,NP,one,C,F,T,cr,cd,y,s,b))⟫

noncomputable def zhuOrderCoverage9:Formula 1 9:=
  zhuOrderCoverage_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8)

theorem zhuOrderCoverage9_closed:zhuOrderCoverage9.FreeClosed:=
  zhuOrderCoverage_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuOrderCoverage9_read (η:Env M 9):
    Formula.satisfies η zhuOrderCoverage9↔ZhuOrderCoverage Z (η.bound 0) (η.bound 1) (η.bound 2)
      (η.bound 3) (η.bound 4) (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8):=
  zhuOrderCoverage_sat_l Z η .. 

include Z ZE in
theorem zhu_class_order_coverage {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (fs:Fin 9→M.Domain)(ss:Fin 9→E.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (ss i))
    (large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuOrderCoverage9 tsec fs)):
    ∃seed:Seed (M:=E) U r T,∃s:Fin 9→(relativeModel ZE T).Domain,
      (∀i,(s i).val=ss i)∧
      ZhuOrderCoverage (la_model_zf_l T ZE seed.transitive) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
        (s 6) (s 7) (s 8):=by
  obtain ⟨seed,iff'⟩:=zhu_class_relative_truth Z ZE base frm all fc fic cv xv tv
    zhuOrderCoverage9 zhuOrderCoverage9_closed fs ss vals
  obtain ⟨s,sr,yes⟩:=iff'.mp large
  exact ⟨seed,s,sr,(zhuOrderCoverage9_read (la_model_zf_l T ZE seed.transitive) _).mp yes⟩

#print axioms zhuOrderCoverage9_read
#print axioms zhu_class_order_coverage
end UltimateL.RouteCol
