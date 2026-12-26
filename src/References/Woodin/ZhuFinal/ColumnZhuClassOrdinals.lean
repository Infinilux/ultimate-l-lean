import ColumnZhuClassZF
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_ground_rank_ge {D μ γ G δ q:M.Domain}
    (ul:Maximal_d (ℳ:=M) D μ)(og:M.IsOrdinal γ)(od:M.IsOrdinal δ)
    (gs:M.IsFunctionSpace J G D γ)(qf:M.IsSetFunctionFromTo J q G δ)
    (qr:∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
      (a=c↔Rp_eq_d γ μ h t)∧(M.mem a c↔∃A,M.mem A μ∧∀d,M.mem d A→Rq_point_d γ h t d)):
    M.MemberSubset γ δ:=by
  obtainₛ (point) k,kf,kr:=⟪i∈γ ↦ a∈δ | ∃h∈G,FactorConst(D,i,h)∧rd_entry0_sat_l(h,a,q)⟫ using J
  case value =>
    intro i ig
    obtain ⟨h,hf,hr⟩:=fn0_constant_l K (A:=D) ig
    have hg: M.mem h G:=(gs h).mpr (fn0_function_l K hf)
    obtain ⟨a,ad,ha⟩:=qf.2.2 h hg
    have hc:FactorConst D i h:=fun x y=>(hr x y).trans (and_congr_right fun _=>⟨fun eq=>fun z=>eq ▸ Iff.rfl,Z.1.eq_of_same_members y i⟩)
    refine ⟨a,ad,⟨h,hg,hc,ha⟩,?_⟩
    rintro c ⟨t,tg,tc,ct⟩
    have eq:=((qr h t a c ha ct).1).mpr ⟨D,ul.1.2.1,fun d dd=>⟨i,ig,(factor_const_read Z hc d i).mpr ⟨dd,rfl⟩,(factor_const_read Z tc d i).mpr ⟨dd,rfl⟩⟩⟩
    exact eq
  have strict i j a c (ia:Rd_entry_d i a k)(jc:Rd_entry_d j c k)(ij:M.mem i j):M.mem a c:=by
    obtain ⟨ig,h,hg,hc,ha⟩:=(kr i a).mp ia
    obtain ⟨jg,t,tg,tc,ct⟩:=(kr j c).mp jc
    exact ((qr h t a c ha ct).2).mpr ⟨D,ul.1.2.1,fun d dd=>⟨i,ig,j,jg,(factor_const_read Z hc d i).mpr ⟨dd,rfl⟩,(factor_const_read Z tc d j).mpr ⟨dd,rfl⟩,ij⟩⟩
  have no:¬M.mem δ γ:=by
    intro dg
    obtainₛ Bad,br:=⟪i∈γ | ∃a∈δ,rd_entry0_sat_l(i,a,k)∧a∈i⟫
    obtain ⟨a,ad,da⟩:=kf.2.2 δ dg
    obtain ⟨i,ib,min⟩:=KP.mem_minimal_exists_d K ⟨δ,(br δ).mpr ⟨dg,a,ad,da,ad⟩⟩
    obtain ⟨ig,a,ad,ia,ai⟩:=(br i).mp ib
    have ag:=og.transitive i ig a ai
    obtain ⟨c,cd,ac⟩:=kf.2.2 a ag
    exact min a ((br a).mpr ⟨ag,c,cd,ac,strict a i c a ac ia ai⟩) ai
  rcases KP.ordinal_trichotomy_l K og od with eq|lt|gt
  · exact eq ▸ fun _ h=>h
  · exact od.transitive γ lt
  · exact (no gt).elim

include Z ZE in
theorem zhu_class_constant_ordinal {e:FullMap M E} {w R S D b C μ P L o γ:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (og:M.IsOrdinal γ) (oz:M.mem o γ):
    ∃f δ,M.IsOrdinal δ∧M.MemberSubset γ δ∧
      FactorConst R γ f∧ZhuClassValue Z e R S o H f (e.map δ):=by
  obtain ⟨η,V,lev,gv⟩:=ZF.v_cover_l J Z γ
  have vt:=v_transitive_l J lev
  obtain ⟨F,X,C₀,Q,h,B,sys⟩:=zhu_system_exists Z ZE base lev (vt γ gv o oz)
  obtain ⟨f,fx,fc⟩:=factor_constant_section Z gv sys.secs sys.car
    (fun x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive og)
  obtain ⟨a,aB,fa⟩:=sys.read.total f fx
  obtain ⟨Y,space⟩:=ZF.exists_functionSpace Z J R γ
  have YX:=factor_ordinal_sections Z og (vt γ gv) sys.secs sys.car space
  obtain ⟨I,δ,k,G,q,od,inv,kf,ko,gs,qf,qo,qr,kr⟩:=
    zhu_invariant_ordinal_rank Z base.real.1 base.dc base.data.map base.data.onto base.ul base.cc space og ⟨o,oz⟩
  obtain ⟨L',ed,rf,rs,lit,rr⟩:=zhu_fixed_ordinal_factor Z ZE e base.data base.ul base.cone base.pc base.order base.hsub base.gen
    space og ⟨o,oz⟩ od inv kf ko gs qf qr kr
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  have eq:=zhu_factor_const_ordinal_image Z ZE e base.real body base.gen sys.secs space og oz YX sys.read fa fc ed rf rs rr
  exact ⟨f,δ,od,zhu_ground_rank_ge Z base.ul og od gs qf qr,fc,V,F,X,C₀,Q,h,B,sys,eq▸fa⟩

include Z ZE in
theorem zhu_class_all_ordinals {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a):
    ∀a,E.IsOrdinal a→ZhuClassHas Z e R S o H a:=by
  intro a oa
  obtain ⟨a₀,oa₀,rfl⟩:=all a oa
  obtain ⟨γ,og,succ⟩:=KP.ordinal_successor_l K oa₀
  have oz:M.mem o γ:=by
    rcases KP.ordinal_trichotomy_l K (Structure.IsOrdinal.of_no_members base.oe) oa₀ with eq|lt|gt
    · exact eq.symm ▸ succ.predecessor_mem
    · exact og.transitive a₀ succ.predecessor_mem o lt
    · exact (base.oe a₀ gt).elim
  obtain ⟨f,δ,od,sub,fc,fv⟩:=zhu_class_constant_ordinal Z ZE base og oz
  exact zhu_class_transitive Z fv (e.mem.mpr (sub a₀ succ.predecessor_mem))

#print axioms zhu_ground_rank_ge
#print axioms zhu_class_constant_ordinal
#print axioms zhu_class_all_ordinals
end UltimateL.RouteCol
