import ColumnDirectClassCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_class_los_delta {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    {n:Nat} {φ:Formula 1 n} (de:φ.IsDelta0) (cl:φ.FreeClosed)
    (fs ss:Fin n→M.Domain) (vals:∀i,VpClassValue Z cf x D a U o (fs i) (ss i))
    {P:(Fin n→M.Domain)→Prop}
    (law:∀u free,Formula.satisfies (⟨u,free⟩:Env M n) φ↔P u):
    GroundLarge (M.mem · U) (fun d=>∃u:Fin n→M.Domain,(∀i,Rd_entry_d d (u i) (fs i))∧P u)↔P ss := by
  obtain ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,rr⟩:=vp_class_common_system Z base fs ss vals
  exact vp_direct_los_pred Z sys de cl fs ss rr law

include Z in
theorem vp_class_carrier_packet {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):
    VpClassSection cf x D cf := by
  refine ⟨A,fn0_of_function_l K base.cfFn,?_⟩
  intro d y dy
  obtain ⟨T,seed⟩:=seed_exists Z y x
  have la:=seed.contains_left Z
  obtain ⟨p,pp,tc⟩:=seed
  exact ⟨y,p,T,dy,pp,tc,la⟩

include Z in
theorem vp_class_const_section {cf x D A z:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (loc:∀d S T,Rd_entry_d d S cf→Seed (M:=M) S x T→La_d T z):
    ∃f,VpClassSection cf x D f∧FactorConst D z f := by
  obtain ⟨V,vr⟩:=KP.exists_pair K z z
  have zv:M.mem z V:=(vr z).mpr (.inl rfl)
  obtain ⟨f,fn,fr⟩:=fn0_constant_l K (A:=D) zv
  refine ⟨f,⟨V,fn,?_⟩,?_⟩
  · intro d y dy
    obtain ⟨dd,rfl⟩:=(fr d y).mp dy
    obtain ⟨S,_,ds⟩:=cfFn.2.2 d dd
    obtain ⟨T,seed⟩:=seed_exists Z S x
    exact (vp_direct_local_read Z cfFn ds seed).mpr (loc d S T ds seed)
  · intro d y
    exact (fr d y).trans (and_congr_right fun _=>⟨fun eq=>eq ▸ fun _=>Iff.rfl,fun h=>Z.1.eq_of_same_members y z h⟩)

include Z in
theorem vp_class_const_ordinal {cf x D A z:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A) (oz:M.IsOrdinal z):
    ∃f,VpClassSection cf x D f∧FactorConst D z f :=
  vp_class_const_section Z cfFn (fun _d _S T _ds seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oz)

include Z in
theorem vp_class_hc_constant_fixed {w cf x D A a U o f b H z:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (ht:M.TransitiveSet H)
    (hc:M.CardinalLessOrEqual J H w) (zh:M.mem z H)
    (loc:∀d S T,Rd_entry_d d S cf→Seed (M:=M) S x T→∀y,M.mem y H→La_d T y)
    (cfz:FactorConst D z f) (fb:VpClassValue Z cf x D a U o f b):
    b=z := by
  obtain ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,fb⟩:=fb
  obtain ⟨η,W,lev,hw⟩:=ZF.v_cover_l J Z H
  have wt:=v_transitive_l J lev
  obtain ⟨V',vr⟩:=KP.exists_unionOfTwo K V W
  have v't:M.TransitiveSet V':=by
    intro a av b ba
    rcases (vr a).mp av with av|aw
    · exact (vr b).mpr (.inl (vt a av b ba))
    · exact (vr b).mpr (.inr (wt a aw b ba))
  obtain ⟨C',F',X',Q',h',B',sys',car'⟩:=vp_direct_system_exists Z base.hw base.xf base.pair base.cfFn base.ord base.dc base.ultra base.cc v't ((vr o).mpr (.inl ov)) base.oe
  have fb':VpDirectValue Q' h' f b:=vp_direct_system_extend Z base.cfFn sys sys' car car' (fun y yv=>(vr y).mpr (.inl yv)) f b fb
  exact vp_direct_hc_constant_fixed Z base.hw base.ultra base.cc sys'.fn sys'.secs sys'.read ht hc sys'.cover
    (fun d Y dY y yh=>by
      obtain ⟨S,ds,yr⟩:=car' d Y dY
      obtain ⟨T,seed⟩:=seed_exists Z S x
      exact (vp_direct_carrier_member Z base.cfFn ds seed ⟨S,ds,yr⟩).mpr ⟨(vr y).mpr (.inr (wt H hw y yh)),loc d S T ds seed y yh⟩)
    z f b zh cfz fb'

#print axioms vp_class_los_delta
#print axioms vp_class_carrier_packet
#print axioms vp_class_const_section
#print axioms vp_class_const_ordinal
#print axioms vp_class_hc_constant_fixed
end UltimateL.RouteCol

