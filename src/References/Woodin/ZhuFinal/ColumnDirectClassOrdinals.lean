import ColumnDirectClassZF
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2700000

include Z in
theorem vp_class_ordinal_image {D U V F X a o C Q h B f α β:M.Domain}
    (sys:VpDirectSystem Z D U V F X a o C Q h B)
    (oa:M.IsOrdinal α) (cf:FactorConst D α f) (fb:VpDirectValue Q h f β):
    M.IsOrdinal β:=by
  let φ:Formula 1 1:=KP.ord0_m .newest
  have d:φ.IsDelta0:=KP.ord0_delta_l _
  have cl:φ.FreeClosed:=KP.ord0_m_freeClosed _ rfl
  have h:=vp_direct_los_pred Z sys d cl (fun _=>f) (fun _=>β) (fun _=>fb)
    (P:=fun u=>M.IsOrdinal (u 0)) (fun u free=>KP.ord0_sat_l K (⟨u,free⟩:Env M 1) .newest)
  exact h.mp ⟨D,sys.ultra.1.2.1,fun d dd=>⟨fun _=>α,fun _=>(factor_const_read Z cf d α).mpr ⟨dd,rfl⟩,oa⟩⟩

include Z in
theorem vp_class_ordinal_constant {w cf x D A a U o α:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (oa:M.IsOrdinal α):
    ∃f β,VpClassValue Z cf x D a U o f β∧FactorConst D α f∧M.IsOrdinal β∧M.MemberSubset α β := by
  obtain ⟨P,pr⟩:=KP.exists_pair K α o
  obtain ⟨η,V,lev,pv⟩:=ZF.v_cover_l J Z P
  have vt:=v_transitive_l J lev
  have av:=vt P pv α ((pr α).mpr (.inl rfl))
  have ov:=vt P pv o ((pr o).mpr (.inr rfl))
  obtain ⟨C,F,X,Q,h,B,sys,car⟩:=vp_direct_system_exists Z base.hw base.xf base.pair base.cfFn base.ord base.dc base.ultra base.cc vt ov base.oe
  have all i (oi:M.IsOrdinal i) (iv:M.mem i V):∀d Y,Rd_entry_d d Y F→M.mem i Y:=by
    intro d Y dy
    obtain ⟨S,ds,yr⟩:=car d Y dy
    obtain ⟨T,seed⟩:=seed_exists Z S x
    exact (vp_direct_carrier_member Z base.cfFn ds seed ⟨S,ds,yr⟩).mpr ⟨iv,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oi⟩
  obtain ⟨f,fx,fc⟩:=vp_direct_constant_section Z av sys.secs (all α oa av)
  obtain ⟨β,bb,fb⟩:=sys.read.total f fx
  have ob:=vp_class_ordinal_image Z sys oa fc fb
  have field i (ia:M.mem i α):∃g,M.mem g X∧FactorConst D i g:=vp_direct_constant_section Z (vt α av i ia) sys.secs (all i (oa.mem ia) (vt α av i ia))
  have img i (ia:M.mem i α):∃g b,M.mem b β∧M.mem g X∧FactorConst D i g∧VpDirectValue Q h g b:=by
    obtain ⟨g,gx,gc⟩:=field i ia
    obtain ⟨b,bB,gb⟩:=sys.read.total g gx
    have bβ:= (vp_direct_member_const Z sys.read gb fb fc (fun p pu=>base.ultra.1.1 p pu)).mpr
      ⟨D,base.ultra.1.2.1,fun d dd=>⟨i,(factor_const_read Z gc d i).mpr ⟨dd,rfl⟩,ia⟩⟩
    exact ⟨g,b,bβ,gx,gc,gb⟩
  obtainₛ (point) k,kf,kr:=⟪i ∈ α ↦ b ∈ β | ∃g∈X,FactorConst(D,i,g)∧VpDirectValue(Q,h,g,b)⟫ using J
  case value =>
    intro i ia
    obtain ⟨g,b,bβ,gx,gc,gb⟩:=img i ia
    refine ⟨b,bβ,⟨g,gx,gc,gb⟩,?_⟩
    rintro c ⟨g',gx',gc',g'c⟩
    exact (sys.read.eq_read g g' b c gb g'c).mp ⟨D,base.ultra.1.2.1,fun d dd=>
      ⟨i,(factor_const_read Z gc d i).mpr ⟨dd,rfl⟩,(factor_const_read Z gc' d i).mpr ⟨dd,rfl⟩⟩⟩
  have strict i j b c (ib:Rd_entry_d i b k) (jc:Rd_entry_d j c k) (ij:M.mem i j):M.mem b c:=by
    obtain ⟨_,g,gx,gc,gb⟩:=(kr i b).mp ib
    obtain ⟨_,g',gx',gc',g'c⟩:=(kr j c).mp jc
    exact (sys.read.mem_read g g' b c gb g'c).mp ⟨D,base.ultra.1.2.1,fun d dd=>
      ⟨i,j,(factor_const_read Z gc d i).mpr ⟨dd,rfl⟩,(factor_const_read Z gc' d j).mpr ⟨dd,rfl⟩,ij⟩⟩
  obtainₛ Bad,br:=⟪i∈α | ∃ b∈i,rd_entry0_sat_l(i,b,k)⟫ using J
  have no:∀i,¬M.mem i Bad:=by
    intro i bad
    obtain ⟨j,jb,min⟩:=KP.mem_minimal_exists_d K ⟨i,bad⟩
    obtain ⟨ja,c,cj,jc⟩:=(br j).mp jb
    have ca:=oa.transitive j ja c cj
    obtain ⟨b,bβ,cb⟩:=kf.2.2 c ca
    have bc:=strict c j b c cb jc cj
    exact min c ((br c).mpr ⟨ca,b,bc,cb⟩) cj
  refine ⟨f,β,⟨V,C,F,X,Q,h,B,vt,ov,sys,car,fb⟩,fc,ob,?_⟩
  intro i ia
  obtain ⟨b,bβ,ib⟩:=kf.2.2 i ia
  have cmp:=KP.ordinal_trichotomy_l K (oa.mem ia) (ob.mem bβ)
  rcases cmp with eq|lt|gt
  · exact eq.symm ▸ bβ
  · exact ob.transitive b bβ i lt
  · exact (no i ((br i).mpr ⟨ia,b,gt,ib⟩)).elim

#print axioms vp_class_ordinal_image
#print axioms vp_class_ordinal_constant
end UltimateL.RouteCol

