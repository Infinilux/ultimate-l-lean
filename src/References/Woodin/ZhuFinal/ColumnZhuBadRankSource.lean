import ColumnZhuBadRankTransfer
import AvgTreeSyncPick
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.RouteCol.AvgTree
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

include Z ZE in
/-- A branchless true ordinal tree remains branchless internally in
any full-member lower copy containing it, and the lower copy has
an actual ordinal rank, without assuming global DC there. -/
theorem zhu_ordinal_tree_rank_down (e:FullMap M E)
    {w α Q F T:M.Domain}{F':E.Domain}
    (hw:M.IsOmega w)(oa:M.IsOrdinal α)(pair:M.IsCartesianProduct J Q w α)
    (fs:Fseq_space_d J w Q F)(tr:Tree_d F T)
    (fs':Fseq_space_d JE (e.map w) (e.map Q) F')
    (no:∀b,E.IsSetFunctionFromTo JE b (e.map w) (e.map Q)→¬Branch_d F' (e.map T) b):
    ∃δ f,Cg_rank_d w Q T δ f:=by
  apply zhu_ordinal_tree_rank Z hw oa pair fs tr
  intro b bf bt
  obtain ⟨x,xp⟩:=avg_branch_left_exists Z pair bf
  have hp:= (gh_ordinal_tree_projection_absolute Z ZE e hw oa pair fs fs' tr (x:=x)).mp ⟨b,bf,bt,xp⟩
  obtain ⟨c,cf,ct,_⟩:=hp
  exact no c cf ct

include Z in
/-- Exact local BAD rank supply. The same literal branchless ordinal
tree is in each local model via actual local constant sections.
All ranks are computed inside the actual local model; no global
choice of ranks or branches is made. -/
theorem zhu_local_bad_rank {R S tsec d w α Q F B:M.Domain}
    (frm:ZhuLocalFrame R S tsec)(dr:M.mem d R)
    (hw:M.IsOmega w)(oa:M.IsOrdinal α)(pair:M.IsCartesianProduct J Q w α)
    (fs:Fseq_space_d J w Q F)(tr:Tree_d F B)
    (no:∀b,M.IsSetFunctionFromTo J b w Q→¬Branch_d F B b)
    (gs:Fin 3→M.Domain)
    (sections:∀i,ZhuSection R S (gs i))
    (entries:∀i,Rd_entry_d d ([w,Q,B].get i) (gs i)):
    VpLocalTruth zhuRankTreeFormula tsec gs d:=by
  obtain ⟨T,dt,tf,tt⟩:=zhu_local_frame_at Z frm dr
  have seed:=frm.read d T dt
  let N:=relativeModel Z T
  let W:=la_model_zf_l T Z tt
  let I:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tt).inj,(la_inner_l Z tt).full⟩
  have loc i v (dv:Rd_entry_d d v (gs i)):ZhuLocal S d v:=by
    obtain ⟨V,fn,lc⟩:=sections i
    exact lc d v dv
  have la i:La_d T ([w,Q,B].get i):=(zhu_local_read Z seed).mp (loc i _ (entries i))
  let u:Fin 3→N.Domain:=fun i=>⟨[w,Q,B].get i,la i⟩
  let w₀:=u 0
  let Q₀:=u 1
  let B₀:=u 2
  let α₀:N.Domain:=⟨α,la_ordinal_l T (ZF.models_kpi_l Z) tt oa⟩
  have hw₀:N.IsOmega w₀:=la_omega_l T Z tt hw
  have oa₀:N.IsOrdinal α₀:=(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oa
  obtain ⟨A,pA⟩:=ZF.exists_cartesianProduct W I w₀ α₀
  have imageA:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pA
  have ae:e.map A=Q:=Z.1.eq_of_same_members _ _ fun x=>(imageA x).trans (pair x).symm
  have aq:A=Q₀:=e.inj ae
  have pair₀:N.IsCartesianProduct I Q₀ w₀ α₀:=aq▸pA
  obtain ⟨F₀,fs₀⟩:=ZF.fseq_space_exists_l I W hw₀ Q₀
  have imageF:=image_fseq_l W Z e.map e.inj e.full hw₀ hw fs₀
  have fe:e.map F₀=F:=Z.1.eq_of_same_members _ _ fun s=>(imageF s).trans (fs s).symm
  have tr₀:Tree_d F₀ B₀:=by
    refine ⟨fun s st=>e.mem.mp (fe.symm▸tr.1 _ (e.mem.mpr st)),?_⟩
    intro s st q qf qs
    exact e.mem.mp (tr.2 _ (e.mem.mpr st) _ (fe▸e.mem.mpr qf)
      ((image_subset_iff_l e.map e.inj e.full).mpr qs))
  obtain ⟨δ,k,rk⟩:=zhu_ordinal_tree_rank_down W Z e hw₀ oa₀ pair₀ fs₀ tr₀ fs no
  have truth:Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩⟩:Env N 3) zhuRankTreeFormula:=
    (zhuRankTreeFormula_read W _).mpr ⟨δ,k,rk⟩
  exact (zhu_local_truth_read Z zhuRankTreeFormula_closed frm.read tf dt loc tt).mpr
    ⟨u,entries,truth⟩

#print axioms zhu_ordinal_tree_rank_down
#print axioms zhu_local_bad_rank
end UltimateL.RouteCol
