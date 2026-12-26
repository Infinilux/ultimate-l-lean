import ColumnZhuBadTreeRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3000000

include Z ZE in
/-- Whole finite BAD-tree rank transfer through the actual class-valued
Martin quotient. An actual local ordinal ranking on a generic-large
body yields a true ranking of the literal target tree, in the true
ambient forcing extension. No claim of arbitrary moved-tree correctness
or external ill-foundedness is used. -/
theorem zhu_class_bad_rank_transfer {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T ω Q B:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (fs:Fin 3→M.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,Q,B].get i))
    (large:GroundLarge (fun p=>E.mem (e.map p) H)
      (VpLocalTruth zhuRankTreeFormula tsec fs)):
    ∃δ k,Cg_rank_d ω Q B δ k:=by
  obtain ⟨seed,iff'⟩:=zhu_class_relative_truth Z ZE base frm all fc fic cv xv tv
    zhuRankTreeFormula zhuRankTreeFormula_closed fs (fun i=>[ω,Q,B].get i) vals
  obtain ⟨s,sr,yes⟩:=iff'.mp large
  let L:=relativeModel ZE T
  let W:=la_model_zf_l T ZE seed.transitive
  let j:FullMap L E:=⟨Subtype.val,(la_inner_l ZE seed.transitive).inj,(la_inner_l ZE seed.transitive).full⟩
  obtain ⟨δ,k,rank⟩:=(zhuRankTreeFormula_read W (⟨s,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l ZE)⟩⟩:Env L 3)).mp yes
  have r':Cg_rank_d (s 0).val (s 1).val (s 2).val δ.val k.val:=
    zhu_tree_rank_full_image W ZE j rank
  have eqω:(s 0).val=ω:=sr 0
  have eqQ:(s 1).val=Q:=sr 1
  have eqB:(s 2).val=B:=sr 2
  exact ⟨δ.val,k.val,eqω▸eqQ▸eqB▸r'⟩

include Z ZE in
theorem zhu_class_bad_branchless {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T ω Q B F:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (fs:Fin 3→M.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,Q,B].get i))
    (large:GroundLarge (fun p=>E.mem (e.map p) H)
      (VpLocalTruth zhuRankTreeFormula tsec fs))
    (hw:E.IsOmega ω)(words:Fseq_space_d JE ω Q F)(tree:Tree_d F B):
    ∀a,E.IsSetFunctionFromTo JE a ω Q→¬Branch_d F B a:=by
  obtain ⟨δ,k,rank⟩:=zhu_class_bad_rank_transfer Z ZE base frm all fc fic cv xv tv fs vals large
  exact fun a af=>Cg_rank_d.no_branch_l ZE hw words tree rank af

#print axioms zhu_class_bad_rank_transfer
#print axioms zhu_class_bad_branchless
end UltimateL.RouteCol
