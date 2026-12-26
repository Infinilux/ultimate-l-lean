import ColumnZhuBadClassPackTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 5000000

include Z ZE in
/-- The actual old genuine canonical certificate source supplies all
local BAD packages. One actual generic condition is enough for full
Łoś since the literal local parameters agree on every degree.
No old BAD-tree ranks or arbitrary local selections are hypotheses. -/
theorem zhu_actual_class_bad_pack {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi Λ P₀ Q C₀ NP one full V F cr cd:M.Domain}
    {H U r T ω Λ' B' Q' C' NP' one' full' V' F':E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (ol:M.IsOrdinal Λ)(np:Npair_d J w NP)
    (source:ZhuGlobalCertFrame Z w Λ P₀ Q C₀ cr cd)
    (words:Fseq_space_d J w C₀ F)(tree:Tree_d F V)
    (allrank:∀y r d,ZhuGlobalCertAt Z w C₀ F V cr cd y r d→∃a,ZhuDiagramRank Z w NP one d a)
    (badEq:∀y r s a,ZhuGlobalCertRank Z w NP one C₀ F V cr cd y r a→ZhuGlobalCertRank Z w NP one C₀ F V cr cd y s a→r=s)
    (badStrict:∀y r a b,ZhuGlobalCertRank Z w NP one C₀ F V cr cd y r a→ZhuGlobalCertRank Z w NP one C₀ F V cr cd y r b→a=b)
    (fs:Fin 10→M.Domain)
    (const:∀i,FactorConst R ([w,Λ,P₀,Q,C₀,NP,one,full,V,F].get i) (fs i))
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,Λ',B',Q',C',NP',one',full',V',F'].get i))
    (hw':E.IsOmega ω):
    Nonempty (ZhuBadRankPack ZE ω Λ' B' Q' C' NP' one' full' F' V'):=by
  obtain ⟨p,pg⟩:=base.gen.inhabited
  have large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuBadPackFormula10 tsec fs):=by
    refine ⟨p,pg,fun d dp=>?_⟩
    have dr:=((base.pc p).mp (base.gen.proper p pg).1).1 d dp
    have sec i:=zhu_class_value_section Z (vals i)
    have ent i:Rd_entry_d d ([w,Λ,P₀,Q,C₀,NP,one,full,V,F].get i) (fs i):=
      (factor_const_read Z (const i) d _).mpr ⟨dr,rfl⟩
    exact zhu_bad_local_truth Z frm dr base.real.1 ol np source words tree allrank badEq badStrict fs sec ent
  exact zhu_class_bad_pack_transfer Z ZE base frm all fc fic cv xv tv fs vals large hw'

#print axioms zhu_actual_class_bad_pack
end UltimateL.RouteCol
