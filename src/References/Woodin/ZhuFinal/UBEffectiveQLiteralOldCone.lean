import UBEffectiveQLiteralBranch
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
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

include Z ZE in
/-- The exact negative effective counterexample descends into an
old real's actual low constructible model, and all reals there
belong to the literal symmetric old domain. The ambient ground
need not have AD or have the old domain as ALL its reals. -/
theorem eff_Q_literal_old_cone (e:FullMap M E)(AE:E.Models ZFC)
    {w R z H h F idx NP o T c:M.Domain}{y x t:E.Domain}
    (hw:M.IsOmega w)(ze:∀a,¬M.mem a z)(ow:M.mem o w)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)
    (tr:M.TransitiveSet H)(rud:Rd_closed_d H)
    (wh:M.mem w H)(fh:M.mem F H)(nh:M.mem NP H)(ih:M.mem idx H)
    (hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (np:Npair_d J w NP)
    (low:∀u U,M.mem u R→Seed (M:=M) z u U→La_d U H∧La_d U h)
    (join:∀a b,M.mem a R→M.mem b R→∃u,M.mem u R∧RelLe z a u∧RelLe z b u)
    (closure:∀u U a,M.mem u R→Seed (M:=M) z u U→La_d U a→Fn0_d w w a→M.mem a R)
    (tree:Tree_d F T)(code:EffOldTreeCode w R F idx o T)(cr:M.mem c R)
    (all:∀a,M.mem a R→EffAnalyticAt Z R F NP T a→VpRudLe w H c a)
    (yf:E.IsSetFunctionFromTo JE y (e.map w) (e.map w))
    (xf:E.IsSetFunctionFromTo JE x (e.map w) (e.map w))
    (tf:E.IsSetFunctionFromTo JE t (e.map w) (e.map w))
    (rp:Rp_d JE (e.map NP) y x t)(branch:Branch_d (e.map F) (e.map T) t):
    VpRudLe (e.map w) (e.map H) (e.map c) y:=by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,br,codeB⟩:=code
  obtain ⟨u,ur,cu,bu⟩:=join c b cr br
  obtain ⟨U,seed⟩:=seed_exists Z z u
  have bU:La_d U b:=(rel_le_seed Z seed).mp bu
  have cU:La_d U c:=(rel_le_seed Z seed).mp cu
  obtain ⟨hU,hu⟩:=low u U ur seed
  have fu:=la_transitive_l U (ZF.models_kpi_l Z) seed.transitive hU fh
  have iu:=la_transitive_l U (ZF.models_kpi_l Z) seed.transitive hU ih
  have nu:=la_transitive_l U (ZF.models_kpi_l Z) seed.transitive hU nh
  let V:=relativeModel Z U
  let ZV:=la_model_zf_l U Z seed.transitive
  let KV:=ZF.modelsKP ZV
  let I:=kp_pair_l KV
  let im:=la_inner_l Z seed.transitive
  let j:FullMap V M:=⟨Subtype.val,im.inj,im.full⟩
  let w0:V.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  let H0:V.Domain:=⟨H,hU⟩
  let h0:V.Domain:=⟨h,hu⟩
  let F0:V.Domain:=⟨F,fu⟩
  let N0:V.Domain:=⟨NP,nu⟩
  let i0:V.Domain:=⟨idx,iu⟩
  let o0:V.Domain:=⟨o,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive ((hw.isOrdinal K).mem ow)⟩
  let b0:V.Domain:=⟨b,bU⟩
  let c0:V.Domain:=⟨c,cU⟩
  obtainₛ T0,tRead:=⟪s∈F0 | ∃i∈w0,rd_entry0_sat_l(s,i,i0)∧rd_entry0_sat_l(i,o0,b0)⟫ using I
  have ent a d f:=image_entry_iff_l j.map j.inj j.full (KP.exists_pair KV) Z.1 a d f
  have eT:j.map T0=T:=Z.1.eq_of_same_members _ _ fun s=>by
    constructor
    · intro st
      obtain ⟨s0,s0t,rfl⟩:=(j.full T0 s).mp st
      obtain ⟨sf,i,iw,si,ib⟩:=(tRead s0).mp s0t
      exact (codeB _ (j.mem.mpr sf)).mpr ⟨j.map i,j.mem.mpr iw,(ent s0 i i0).mp si,(ent i o0 b0).mp ib⟩
    · intro st
      have sf:=tree.1 s st
      obtain ⟨s0,s0f,rfl⟩:=(j.full F0 s).mp sf
      obtain ⟨i,iw,si,ib⟩:=(codeB _ sf).mp st
      obtain ⟨i1,iw1,rfl⟩:=(j.full w0 i).mp iw
      exact j.mem.mpr ((tRead s0).mpr ⟨s0f,i1,iw1,(ent s0 i1 i0).mpr si,(ent i1 o0 b0).mpr ib⟩)
  have AC:=ordinal_real_relative_zfc Z hw (fun a ha=>(ze a ha).elim) (fn0_of_function_l K (typed u ur)) seed
  have hw0:V.IsOmega w0:=la_omega_l U Z seed.transitive hw
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE hw
  have tr0:V.TransitiveSet H0:=fun a ah b ba=>tr a.val ah b.val ba
  have rud0:Rd_closed_d H0:=by
    intro op a b c ah bh ch v val
    exact rud op a.val b.val c.val ah bh ch v.val (eff_rud_graph_image Z ZV j op val)
  have wh0:V.mem w0 H0:=wh
  have fh0:V.mem F0 H0:=fh
  have nh0:V.mem N0 H0:=nh
  have ff:V.IsSetFunctionFromTo I h0 w0 H0:=fn0_function_l KV
    ((rq_fn_image_l ZV Z j.map j.inj j.full w0 H0 h0).mpr (fn0_of_function_l K hf))
  have fo:V.IsSetSurjectiveOnto I h0 w0 H0:=by
    intro a aa
    obtain ⟨n,nw,na⟩:=ho a.val aa
    obtain ⟨n0,n0w,en⟩:=(j.full w0 n).mp nw
    exact ⟨n0,n0w,(ent n0 a h0).mpr (en.symm ▸ na)⟩
  have count:=ZFC.surjection_bound_l I AC ff fo
  obtain ⟨L0,prod⟩:=ZF.exists_cartesianProduct ZV I w0 w0
  have np0:=vp_npair_reflect ZV Z j (w:=w0) (NP:=N0) np
  have tree0:Tree_d F0 T0:=(vp_tree_image_iff j).mpr (eT.symm ▸ tree)
  have cf:Fn0_d w0 w0 c0:=(rq_fn_image_l ZV Z j.map j.inj j.full w0 w0 c0).mpr
    (fn0_of_function_l K (typed c cr))
  let ej:=j.composed e
  have et:ej.map T0=e.map T:=congrArg e.map eT
  have branch0:Branch_d (ej.map F0) (ej.map T0) t:=et.symm ▸ branch
  obtain ⟨v,a,s,vf,af,sf,rp0,br0,no⟩:=eff_bad_down_at ZV ZE ej AC AE hw0 hw'
    (ZFC.dc_l I AC hw0) tr0 rud0 count wh0 fh0 nh0 prod np0 tree0 cf yf xf tf rp branch0 bad
  have vf':M.IsSetFunctionFromTo J v.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV vf)
  have af':M.IsSetFunctionFromTo J a.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV af)
  have sf':M.IsSetFunctionFromTo J s.val w w:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    j.map j.inj j.full (fn0_function_l KV sf)
  have vo:=closure u U v.val ur seed v.property (fn0_of_function_l K vf')
  have ao:=closure u U a.val ur seed a.property (fn0_of_function_l K af')
  have so:=closure u U s.val ur seed s.property (fn0_of_function_l K sf')
  exact no ((vp_rud_le_image Z ZV j).mpr (all v.val vo ⟨a.val,ao,s.val,so,
    vp_rp_image Z ZV j np0 (fn0_function_l KV vf) (fn0_function_l KV af) rp0,
    eT ▸ (vp_branch_image_iff j).mp br0⟩))

#print axioms eff_Q_literal_old_cone
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
