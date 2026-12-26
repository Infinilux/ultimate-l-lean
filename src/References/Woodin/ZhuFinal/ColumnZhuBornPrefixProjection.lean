import ColumnZhuReverseHighName
import ColumnZhuProductCollapsedOrder
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

include CM in
/-- The true projected prefix is defined within a genuine low
background by bounded separation, not by an external name lift. -/
theorem zhu_bg_read_prefix_projection
    {D Q R K P H J:M.Domain}(B:ZhuLowBackground CM D Q R K)
    (pY:M.mem P B.Y)(hY:M.mem H B.Y)
    (qr:∀p,M.mem p P→M.IsSetRelation I p)
    (read:∀p,M.mem p J↔Fp_project_d I P (fun q=>M.mem q H) p):
    M.mem J B.Y:=by
  obtain ⟨hn,CY⟩:=B.target_native CM
  let E:=rt_model_l B.Y hn
  let EZ:=ZFC.models_zf_l CY
  let P0:E.Domain:=⟨P,pY⟩
  let H0:E.Domain:=⟨H,hY⟩
  obtainₛ V,vr:=⟪p∈P0 | ∃q∈H0,ZhuPrefixLe(q,p)⟫
  have ni:Function.Injective (Subtype.val:E.Domain→M.Domain):=fun _ _ eq=>Subtype.ext eq
  have nf:∀a:E.Domain,∀x,M.mem x a.val↔∃v:E.Domain,E.mem v a∧v.val=x:=fun a x=>⟨
    fun h=>⟨⟨x,B.Ytr a.val a.property x h⟩,h,rfl⟩,fun ⟨v,h,eq⟩=>eq ▸ h⟩
  have le (p q:E.Domain)(pp:M.mem p.val P):ZhuPrefixLe q p↔Fp_le_d I q.val p.val:=by
    let σ:Env E 2:=⟨fun i=>[q,p].get i,fun _=>p⟩
    let φ:=zhu_prefix_le_m (.bound (0:Fin 2)) (.bound 1)
    have rd0:Formula.satisfies σ φ↔ZhuPrefixLe q p:=
      zhu_prefix_le_read EZ.1 σ (.bound 0) (.bound 1)
    have rd1:Formula.satisfies (image_env_l (Subtype.val:E.Domain→M.Domain) σ) φ↔ZhuPrefixLe q.val p.val:=
      zhu_prefix_le_read Z.1 (image_env_l (Subtype.val:E.Domain→M.Domain) σ) (.bound 0) (.bound 1)
    exact rd0.symm.trans
      ((delta0_image_l (Subtype.val:E.Domain→M.Domain) ni nf (zhu_prefix_le_delta ..) σ).trans
      (rd1.trans (zhu_prefix_le_iff Z (qr p.val pp))))
  have eq:V.val=J:=Z.1.eq_of_same_members _ _ fun p=>by
    constructor
    · intro hp
      let p0:E.Domain:=⟨p,B.Ytr V.val V.property p hp⟩
      obtain ⟨pp,q,qh,qp⟩:=(vr p0).mp hp
      exact (read p).mpr ⟨pp,q.val,qh,(le p0 q pp).mp qp⟩
    · intro hp
      obtain ⟨pp,q,qh,qp⟩:=(read p).mp hp
      let p0:E.Domain:=⟨p,B.Ytr P pY p pp⟩
      let q0:E.Domain:=⟨q,B.Ytr H hY q qh⟩
      exact (vr p0).mpr ⟨pp,q0,qh,(le p0 q0 pp).mpr qp⟩
  exact eq ▸ V.property

variable {w η C A : M.Domain} {Φ : List Lr_formula}
include CM in
/-- A projected shorter prefix is actually born in the SAME
evaluated low union provided the longer accepted filter is born.
Finite products use exact-length conditions; this projection is not
incorrectly identified with intersection of the two condition sets. -/
theorem zhu_born_prefix_projection
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {n P R b P0 H J:M.Domain}(nw:M.mem n w)
    (old:Fp_stage_d Z w η n P R b)
    (pe:Rd_entry_d P P0 S.F0)
    (born:ZhuLowBorn CM w η S.X S.W0 S.F0 H)
    (qr:∀p,M.mem p P0→M.IsSetRelation I p)
    (read:∀p,M.mem p J↔Fp_project_d I P0 (fun q=>M.mem q H) p):
    ZhuLowBorn CM w η S.X S.W0 S.F0 J:=by
  obtain ⟨i,k,l,j,si,sj,iw,kw,lw,jw,sk,sl,sj',ni,B,HY,_⟩:=
    zhu_born_stage_pair CM S hw fn woodin inc nw born born
  have ij:M.mem i j:=by
    have kj:M.mem k j:=(sj' k).mpr (.inl sl.predecessor_mem)
    exact ((hw.isOrdinal (ZF.modelsKP Z)).mem jw).transitive k kj i sk.predecessor_mem
  have ijδ:=zhu_stage_mono CM hw fn woodin inc i j si.delta sj.delta ij si.edge sj.edge
  obtain ⟨wi,_,hwi,wiδ,ri,_,_,_⟩:=woodin i si.delta si.edge
  obtain ⟨wj,_,hwj,wjδ,rj,_,_,_⟩:=woodin j sj.delta sj.edge
  have wδi:M.mem w si.delta:=hwi.eq_l Z.1 hw ▸ wiδ
  have cut t κ (tn:M.mem t n)(tk:Rd_entry_d t κ η):M.mem κ si.delta:=
    zhu_stage_mono CM hw fn woodin inc t i κ si.delta (ni t tn) tk si.edge
  have pRank:=zhu_prefix_rank_bound CM hw old sj.rank rj.isLimitOrdinal ijδ ri.isCardinal.1 wδi nw cut
  have pLow:M.mem P0 B.D:=(S.F0iso.member P sj.rankSet P0 B.D pe B.rankEdge).mp pRank
  have gg:=ZhuLowBackground.ground_filter CM B.data.base
  have jLow:=zhu_bg_read_prefix_projection CM B.data.base (gg.1 _ pLow) HY qr read
  exact zhu_low_stage_born CM iw jw ij B jLow

#print axioms zhu_bg_read_prefix_projection
#print axioms zhu_born_prefix_projection
end UltimateL.RouteCol
