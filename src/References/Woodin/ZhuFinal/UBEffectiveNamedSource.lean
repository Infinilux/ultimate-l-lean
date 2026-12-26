import UBEffectiveDigitNameValue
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

include Z in
theorem eff_actual_named_common_source {w R z:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)
    (ze:∀a,¬M.mem a z)(zw:M.mem z w):
    ∃H h F idx L A N D b C U P O Q V k o τ,
      EffCommonAnalyticSource Z w R z H h F idx L A N D b C U P O Q V k∧
      M.mem o w∧M.SuccessorOf o z∧
      (∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T∧EffOldTreeCode w R F idx o T)∧
      M.mem F Q∧(∀T,M.mem T Q→Rd_entry_d T F V)∧EffDigitName Z w R F N Q F τ:=by
  obtain ⟨H,h,F,idx,L,A,N,D,b,C,U,P,O,Q,V,k,src⟩:=eff_actual_common_source Z real ad dc ze zw
  obtain ⟨o,succ,ow⟩:=real.1.1.2 z zw
  have ne:z≠o:=fun eq=>ze z (eq.symm ▸ succ.predecessor_mem)
  have qr T:M.mem T Q↔EffAnalyticOnly Z w R H F N T∧EffOldTreeCode w R F idx o T:=
    (src.qr T).trans ⟨fun t=>⟨t,eff_old_tree_code Z real src.base.num zw ow ne t.1.1⟩,And.left⟩
  obtain ⟨top,all⟩:=eff_analytic_top Z real src.np src.qr src.qorder
  obtain ⟨τ,name⟩:=eff_digit_name_exists Z (w:=w) (R:=R) (F:=F) (N:=N) top
  exact ⟨H,h,F,idx,L,A,N,D,b,C,U,P,O,Q,V,k,o,τ,src,ow,succ,qr,top,all,name⟩

include Z ZE in
theorem eff_coded_image (e:FullMap M E) {w R H F N idx o Q V:M.Domain}{Q' V':E.Domain}
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(np:Npair_d J w N)
    (qlaw:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T∧EffOldTreeCode w R F idx o T)
    (vord:∀T U,Rd_entry_d T U V↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F N T U)
    (vrel:M.IsSetRelation J V)
    (qr:∀T,E.mem T Q'↔EffAnalyticOnly ZE (e.map w) (e.map R) (e.map H) (e.map F) (e.map N) T∧
      EffOldTreeCode (e.map w) (e.map R) (e.map F) (e.map idx) (e.map o) T)
    (orr:∀T U,Rd_entry_d T U V'↔E.mem T Q'∧E.mem U Q'∧EffAnalyticIncl ZE (e.map R) (e.map F) (e.map N) T U)
    (orel:E.IsSetRelation JE V'):
    e.map Q=Q'∧e.map V=V':=by
  have eqQ:e.map Q=Q':=by
    apply ZE.1.eq_of_same_members
    intro T
    constructor
    · intro tq
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q T).mp tq
      obtain ⟨a,c⟩:=(qlaw T0).mp tq0
      exact (qr _).mpr ⟨(eff_analytic_only_typed_image ZE Z e typed np).mp a,(eff_old_tree_code_image ZE Z e).mp c⟩
    · intro tq
      obtain ⟨a,c⟩:=(qr T).mp tq
      obtain ⟨T0,et⟩:=eff_old_coded_tree_capture ZE Z e a.1.1 c
      subst T
      exact e.mem.mpr ((qlaw T0).mpr ⟨(eff_analytic_only_typed_image ZE Z e typed np).mpr a,
        (eff_old_tree_code_image ZE Z e).mpr c⟩)
  have imrel:=relation_image_l K KE e.map e.full vrel
  refine ⟨eqQ,?_⟩
  apply imrel.eq_of_pairMember_iff ZE.1 orel
  intro T U
  constructor
  · intro tu
    obtain ⟨T0,U0,t0,rfl,rfl⟩:=(image_entries_l e.map e.full vrel T U).mp tu
    obtain ⟨tq,uq,sub⟩:=(vord T0 U0).mp t0
    exact (orr _ _).mpr ⟨eqQ ▸ e.mem.mpr tq,eqQ ▸ e.mem.mpr uq,(eff_analytic_incl_typed_image ZE Z e typed np).mp sub⟩
  · intro tu
    obtain ⟨tq,uq,sub⟩:=(orr T U).mp tu
    obtain ⟨T0,tq0,rfl⟩:=(e.full Q T).mp (eqQ.symm ▸ tq)
    obtain ⟨U0,uq0,rfl⟩:=(e.full Q U).mp (eqQ.symm ▸ uq)
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 T0 U0 V).mp
      ((vord T0 U0).mpr ⟨tq0,uq0,(eff_analytic_incl_typed_image ZE Z e typed np).mpr sub⟩)

include Z ZE in
/-- The actual N-generic analytic real with its canonical name, exact
old real coverage and exact native ordinary forcing interpretation. -/
theorem eff_named_generic_source (e:FullMap M E) (AE:E.Models ZFC)
    {w R z H h F idx L A N D b C U P O Q V k τ:M.Domain}{G:E.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A N D b C U P O Q V k)
    (top:M.mem F Q)(name:EffDigitName Z w R F N Q F τ)
    (ords:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧e.map b=a)
    (gsub:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G)):
    ∃G0 r, E.MemberSubset G0 (e.map P)∧
      Generic_d M P O P (fun p=>E.mem (e.map p) G0)∧
      E.IsSetFunctionFromTo JE r (e.map w) (e.map w)∧
      (∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧
        ∃p,E.mem (e.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)∧
      (∀c,M.mem c R→VpRudLe (e.map w) (e.map H) (e.map c) r)∧
      ∃s:FullMap (extension_l M Z Q V Q (fun q=>E.mem (e.map q) G)) E,
        (∀a y,Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y→s.map y=e.map a)∧
        ∃u,Qval_d M Q V Q (fun q=>E.mem (e.map q) G) τ u∧s.map u=r:=by
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE src.real.1
  obtain ⟨G0,r,gs,readG,gen0,rf,read,cov⟩:=eff_analytic_generic_coverage Z ZE e AE
    src.real hw' src.ze ords src.base src.nh src.np src.hf src.ho src.low src.B src.ul src.cc src.cone
    src.br src.cr src.pc src.order src.qr src.kf src.body src.refl src.dense gsub gen
  obtain ⟨s,law⟩:=actual_generic_full_map Z ZE e src.qcond gsub gen
  have ground a y(h:Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y):s.map y=e.map a:=by
    obtain ⟨b0,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE Z e src.qcond gsub gen bg s law ck ty
  have votes:=eff_digit_votes Z ZE e rf src.kf src.body readG gsub read
  have bg:E.mem (e.map F) G:=by
    obtain ⟨T,Tg⟩:=gen.inhabited
    exact gen.upward T F Tg top ((src.qorder T F).mpr ⟨(gen.proper T Tg).1,top,fun y yr hit=>by
      obtain ⟨x,xr,t,tr,rp,br⟩:=hit
      exact ⟨x,xr,t,tr,rp,fun _ h _=>h⟩⟩)
  obtain ⟨u,uv,eq⟩:=eff_digit_name_value Z ZE e src.qcond gen top name rf votes s
    (fun a σ v ck val=>ground a v ⟨F,σ,bg,ck,val⟩)
  exact ⟨G0,r,gs,gen0,rf,read,cov,s,ground,u,uv,eq⟩

#print axioms eff_actual_named_common_source
#print axioms eff_coded_image
#print axioms eff_named_generic_source
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
