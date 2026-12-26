import ColumnDirectClassOrdinals
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_class_all_ordinals {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):
    ∀α,M.IsOrdinal α→VpClassHas Z cf x D a U o α := by
  intro α oa
  obtain ⟨t,ot,succ⟩:=KP.ordinal_successor_l K oa
  obtain ⟨f,β,bv,fc,ob,sub⟩:=vp_class_ordinal_constant Z base ot
  exact vp_class_transitive Z ⟨f,bv⟩ (sub α succ.predecessor_mem)

include Z in
theorem vp_class_literal_real {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):
    ∃f,VpClassValue Z cf x D a U o f x∧FactorConst D x f := by
  obtain ⟨H,h,ht,xh,fn,inj⟩:=actual_real_hc_zf Z base.hw base.xf
  have count:M.CardinalLessOrEqual J H w:=⟨h,fn0_function_l K fn,fun a b i ai bi=>
    inj a (fn.bound_l ai).1 b (fn.bound_l bi).1 i (fn.bound_l ai).2 ai bi⟩
  obtain ⟨T,tc⟩:=tc_within_l (ZF.separates_l Z) ht xh
  have th:=tc.2.2 H ht xh
  obtain ⟨j,ji⟩:=ZF.exists_inclusionInjection Z J th
  obtain ⟨k,ki⟩:=count
  have ct:=ZF.exists_compositionInjection Z J ji ki
  have local' d S V (ds:Rd_entry_d d S cf) (seed:Seed (M:=M) S x V) :
      ∀y,M.mem y T→La_d V y:=by
    obtain ⟨p,pp,tv⟩:=seed
    have xv:=tv.1 p tv.2.1 x ((pp x).mpr (.inr rfl))
    have sub:=tc.2.2 V tv.1 xv
    exact fun y yt=>la_transitive_l V (ZF.models_kpi_l Z) tv.1 (la_seed_l V (ZF.models_kpi_l Z)) (sub y yt)
  obtain ⟨f,fs,fc⟩:=vp_class_const_section Z base.cfFn (fun d S V ds seed=>local' d S V ds seed x tc.2.1)
  obtain ⟨b,bv⟩:=vp_class_value_exists Z base fs
  have eq:=vp_class_hc_constant_fixed Z base tc.1 ct tc.2.1 local' fc bv
  exact ⟨f,eq ▸ bv,fc⟩

#print axioms vp_class_all_ordinals
#print axioms vp_class_literal_real
end UltimateL.RouteCol

