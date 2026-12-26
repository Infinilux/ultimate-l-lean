import ColumnZhuGroundTraceCode
import ColumnZhuClassPins
import ColumnZhuClassIdentify
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 4000000

/-- The literal ordinal packet is computed in the old model BEFORE
the analytic positive generic is chosen. -/
structure ZhuGroundClassCode (w R S D b C μ o:M.Domain) where
  γ:M.Domain
  Y:M.Domain
  I:M.Domain
  δ:M.Domain
  k:M.Domain
  G:M.Domain
  q:M.Domain
  U:M.Domain
  ordγ:M.IsOrdinal γ
  wg:M.MemberSubset w γ
  sg:M.MemberSubset S γ
  og:M.mem o γ
  space:M.IsFunctionSpace J Y R γ
  ordδ:M.IsOrdinal δ
  inv:∀f,M.mem f I↔M.mem f Y∧ZhuInvariant (M:=M) b f
  kf:M.IsSetFunctionFromTo J k I δ
  ko:M.IsSetSurjectiveOnto J k I δ
  gspace:M.IsFunctionSpace J G D γ
  qf:M.IsSetFunctionFromTo J q G δ
  qr:∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
    (a=c↔Rp_eq_d γ μ h t)∧(M.mem a c↔∃B,M.mem B μ∧∀d,M.mem d B→Rq_point_d γ h t d)
  kr:∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c
  code:ZhuCodeImage (M:=M) b D C S I δ k U

include Z in
theorem zhu_ground_class_code {w R S D b C μ o:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(data:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D μ)(cc:Cc_d w D μ)(ord:∀a,M.mem a S→M.IsOrdinal a)(ow:M.mem o w):
    Nonempty (ZhuGroundClassCode Z w R S D b C μ o):=by
  obtain ⟨γ,Y,I,δ,k,G,q,U,og,wg,sg,zo,ys,od,inv,kf,ko,gs,qf,qr,kr,code⟩:=
    zhu_ground_trace_code Z hw dc data ul cc ord ow
  exact ⟨⟨γ,Y,I,δ,k,G,q,U,og,wg,sg,zo,ys,od,inv,kf,ko,gs,qf,qr,kr,code⟩⟩

include Z ZE in
theorem zhu_ground_class_values {e:FullMap M E}{w R S D b C μ P L o:M.Domain}{H r:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (code:ZhuGroundClassCode Z w R S D b C μ o)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a):
    ∃tsec fS fi T,ZhuLocalFrame R S tsec∧FactorConst R S fS∧
      (∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)∧
      ZhuClassValue Z e R S o H fS (e.map code.U)∧
      ZhuClassValue Z e R S o H fi r∧ZhuClassValue Z e R S o H tsec T∧
      Seed (M:=E) (e.map code.U) r T∧
      ∀a,ZhuClassHas Z e R S o H a↔La_d T a:=by
  obtain ⟨fS,fi,fc,fic,cv,xv⟩:=zhu_class_pins Z ZE base code.ordγ code.og code.sg
    code.space code.ordδ code.inv code.kf code.ko code.gspace code.qf code.qr code.kr code.code rr rd
  obtain ⟨tsec,frm⟩:=zhu_seed_section Z base.real base.ord
  obtain ⟨T,tv⟩:=zhu_class_value_exists Z ZE base frm.sec
  obtain ⟨seed,id⟩:=zhu_class_identify Z ZE base frm all fc fic cv xv tv
  exact ⟨tsec,fS,fi,T,frm,fc,fic,cv,xv,tv,seed,id⟩

#print axioms zhu_ground_class_code
#print axioms zhu_ground_class_values
end UltimateL.RouteCol
