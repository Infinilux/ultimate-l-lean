import UBEffectiveBadDown
import ColumnCollapseDigitReflect
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

include Z ZE in
/-- An analytic condition whose old projection is inside an effective
cone has its entire new projection inside the same effective cone.
The true HC counterexample descends to the genuine low L(z,u). -/
theorem eff_old_cone_branch (e:FullMap M E) (AE:E.Models ZFC)
    {w R z H h F idx L P N T c:M.Domain}{y x t:E.Domain}
    (real:Baire_d J w R)(hw':E.IsOmega (e.map w))(ze:∀a,¬M.mem a z)
    (ords:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧e.map b=a)
    (base:EffGameBase Z w H F idx L P)(nh:M.mem N H)(np:Npair_d J w N)
    (hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (low:∀u U,M.mem u R→Seed (M:=M) z u U→
      La_d U H∧La_d U h∧La_d U F∧La_d U idx∧La_d U L∧La_d U P∧La_d U N)
    (tree:Tree_d F T)(cr:M.mem c R)
    (all:∀a,M.mem a R→EffAnalyticAt Z R F N T a→VpRudLe w H c a)
    (yf:E.IsSetFunctionFromTo JE y (e.map w) (e.map w))
    (xf:E.IsSetFunctionFromTo JE x (e.map w) (e.map w))
    (tf:E.IsSetFunctionFromTo JE t (e.map w) (e.map w))
    (rp:Rp_d JE (e.map N) y x t)(branch:Branch_d (e.map F) (e.map T) t):
    VpRudLe (e.map w) (e.map H) (e.map c) y:=by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,br,code⟩:=vp_tree_real_code Z real base.space tree.1
  obtain ⟨u,ur,cu,bu⟩:=rel_le_canonical_pair Z (S:=z) real cr br
  obtain ⟨U,seed⟩:=seed_exists Z z u
  have Tu:La_d U T:=(rel_le_seed Z seed).mp ((code z u).mpr bu)
  have cU:La_d U c:=(rel_le_seed Z seed).mp cu
  obtain ⟨hU,hu,fu,iu,lu,pu,nu⟩:=low u U ur seed
  let V:=relativeModel Z U
  let ZV:=la_model_zf_l U Z seed.transitive
  let KV:=ZF.modelsKP ZV
  let I:=kp_pair_l KV
  let im:=la_inner_l Z seed.transitive
  let j:FullMap V M:=⟨Subtype.val,im.inj,im.full⟩
  let w0:V.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let H0:V.Domain:=⟨H,hU⟩
  let h0:V.Domain:=⟨h,hu⟩
  let F0:V.Domain:=⟨F,fu⟩
  let N0:V.Domain:=⟨N,nu⟩
  let T0:V.Domain:=⟨T,Tu⟩
  let c0:V.Domain:=⟨c,cU⟩
  have AC:=ordinal_real_relative_zfc Z real.1 (fun a ha=>(ze a ha).elim) (fn0_of_function_l K ((real.2 u).mp ur)) seed
  have hw0:V.IsOmega w0:=la_omega_l U Z seed.transitive real.1
  have tr:V.TransitiveSet H0:=fun a ah b ba=>base.tr a.val ah b.val ba
  have rud:Rd_closed_d H0:=by
    intro op a b c ah bh ch v val
    exact base.rud op a.val b.val c.val ah bh ch v.val (eff_rud_graph_image Z ZV j op val)
  have wh:V.mem w0 H0:=base.wh
  have fh:V.mem F0 H0:=base.fh
  have nh0:V.mem N0 H0:=nh
  have ff:V.IsSetFunctionFromTo I h0 w0 H0:=fn0_function_l KV
    ((rq_fn_image_l ZV Z j.map j.inj j.full w0 H0 h0).mpr (fn0_of_function_l K hf))
  have fo:V.IsSetSurjectiveOnto I h0 w0 H0:=by
    intro a aa
    obtain ⟨n,nw,na⟩:=ho a.val aa
    obtain ⟨n0,n0w,en⟩:=(j.full w0 n).mp nw
    exact ⟨n0,n0w,(image_entry_iff_l j.map j.inj j.full (KP.exists_pair KV) Z.1 n0 a h0).mpr (en.symm ▸ na)⟩
  have count:=ZFC.surjection_bound_l I AC ff fo
  obtain ⟨L0,prod⟩:=ZF.exists_cartesianProduct ZV I w0 w0
  have np0:=vp_npair_reflect ZV Z j (w:=w0) (NP:=N0) np
  have tree0:Tree_d F0 T0:=(vp_tree_image_iff j).mpr tree
  have cf:Fn0_d w0 w0 c0:=(rq_fn_image_l ZV Z j.map j.inj j.full w0 w0 c0).mpr
    (fn0_of_function_l K ((real.2 c).mp cr))
  let ej:=j.composed e
  have ord0 a (oa:E.IsOrdinal a):∃b,V.IsOrdinal b∧ej.map b=a:=by
    obtain ⟨b,ob,rfl⟩:=ords a oa
    let b0:V.Domain:=⟨b,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive ob⟩
    exact ⟨b0,image_ordinal_reflect_l j.map j.inj j.full Z.1 ob,rfl⟩
  obtain ⟨v,a,s,vf,af,sf,rp0,br0,no⟩:=eff_bad_down ZV ZE ej AC AE hw0 hw'
    (ZFC.dc_l I AC hw0) ord0 tr rud count wh fh nh0 prod np0 tree0 cf yf xf tf rp branch bad
  have vf':M.IsSetFunctionFromTo J v.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV vf)
  have af':M.IsSetFunctionFromTo J a.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV af)
  have sf':M.IsSetFunctionFromTo J s.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV sf)
  exact no ((vp_rud_le_image Z ZV j).mpr (all v.val ((real.2 v.val).mpr vf') ⟨a.val,
    (real.2 a.val).mpr af',s.val,(real.2 s.val).mpr sf',vp_rp_image Z ZV j np0
    (fn0_function_l KV vf) (fn0_function_l KV af) rp0,(vp_branch_image_iff j).mp br0⟩))

#print axioms eff_old_cone_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
