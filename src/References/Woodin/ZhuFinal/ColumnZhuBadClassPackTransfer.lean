import ColumnZhuBadPackImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z ZE in
/-- The entire actual existential BAD rank package transfers through
the Martin class quotient into the literal relative L(U,r), and its
full-member image is a genuine package in the TRUE outer model.
The global certificate tree and all finite read parameters are the
same class values; no arbitrary external choice of rank sections. -/
theorem zhu_class_bad_pack_transfer {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T:E.Domain}
    {ω Λ B Q C' NP one full V F:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (fs:Fin 10→M.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,Λ,B,Q,C',NP,one,full,V,F].get i))
    (large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuBadPackFormula10 tsec fs))
    (hw:E.IsOmega ω):
    Nonempty (ZhuBadRankPack ZE ω Λ B Q C' NP one full F V):=by
  obtain ⟨seed,iff'⟩:=zhu_class_relative_truth Z ZE base frm all fc fic cv xv tv
    zhuBadPackFormula10 zhuBadPackFormula10_closed fs (fun i=>[ω,Λ,B,Q,C',NP,one,full,V,F].get i) vals
  obtain ⟨s,sr,yes⟩:=iff'.mp large
  let N:=relativeModel ZE T
  let W:=la_model_zf_l T ZE seed.transitive
  let j:FullMap N E:=⟨Subtype.val,(la_inner_l ZE seed.transitive).inj,(la_inner_l ZE seed.transitive).full⟩
  obtain ⟨p⟩:=(zhuBadPackFormula10_read W (⟨s,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l ZE)⟩⟩:Env N 10)).mp yes
  have hω:N.IsOmega (s 0):=la_omega_l T ZE seed.transitive (sr 0 ▸ hw)
  have p' := zhu_bad_rank_pack_image W ZE j hω p
  have eq0:(s 0).val=ω:=sr 0
  have eq1:(s 1).val=Λ:=sr 1
  have eq2:(s 2).val=B:=sr 2
  have eq3:(s 3).val=Q:=sr 3
  have eq4:(s 4).val=C':=sr 4
  have eq5:(s 5).val=NP:=sr 5
  have eq6:(s 6).val=one:=sr 6
  have eq7:(s 7).val=full:=sr 7
  have eq8:(s 8).val=V:=sr 8
  have eq9:(s 9).val=F:=sr 9
  exact ⟨eq0▸eq1▸eq2▸eq3▸eq4▸eq5▸eq6▸eq7▸eq8▸eq9▸p'⟩

#print axioms zhu_class_bad_pack_transfer
end UltimateL.RouteCol
