import ColumnDirectCollect
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

structure VpDirectBase (w x cf D A a o U:M.Domain):Prop where
  hw:M.IsOmega w
  xf:Fn0_d w w x
  pair:KPair_d M a cf x
  cfFn:M.IsSetFunctionFromTo J cf D A
  ord:∀d S,Rd_entry_d d S cf→∀i,M.mem i S→M.IsOrdinal i
  dc:Dc_d J w
  ultra:Maximal_d (ℳ:=M) D U
  cc:FilterZF.Cc_d w D U
  oe:∀z,¬M.mem z o

def VpClassSection (cf x D f:M.Domain):Prop :=
  ∃V,Fn0_d D V f∧∀d y,Rd_entry_d d y f→VpPacketLocal cf x d y

def VpClassValue (cf x D a U o f b:M.Domain):Prop :=
  ∃V C F X Q h B,M.TransitiveSet V∧M.mem o V∧
    VpDirectSystem Z D U V F X a o C Q h B∧
    (∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y)∧VpDirectValue Q h f b

include Z in
theorem vp_class_value_section {cf x D a U o f b:M.Domain}
    (val:VpClassValue Z cf x D a U o f b):VpClassSection cf x D f := by
  obtain ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,fb⟩:=val
  have fx: M.mem f X:=(sys.read.bounds f b fb).1
  obtain ⟨fn,law⟩:=(sys.secs f).mp fx
  refine ⟨V,fn,?_⟩
  intro d y dy
  obtain ⟨Y,_,dY⟩:=sys.fn.2.2 d ((fn0_function_l K fn).input_mem_of_pairMember dy)
  obtain ⟨S,ds,yr⟩:=car d Y dY
  obtain ⟨_,p,T,pp,tc,la⟩:=(yr y).mp (law d Y y dY dy)
  exact ⟨S,p,T,ds,pp,tc,la⟩

include Z in
theorem vp_class_sections_in {cf x D A a U o V W C F X Q h B f:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (sys:VpDirectSystem Z D U W F X a o C Q h B)
    (car:∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x W d Y)
    (sub:M.MemberSubset V W) (fn:Fn0_d D V f)
    (local':∀d y,Rd_entry_d d y f→VpPacketLocal cf x d y):
    M.mem f X := by
  refine (sys.secs f).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro p pf
    obtain ⟨d,dd,y,yv,r,s,rs1,rs2,pp⟩:=fn.1 p pf
    exact ⟨d,dd,y,sub y yv,r,s,rs1,rs2,pp⟩
  · refine ⟨?_,?_⟩
    · intro d dd
      obtain ⟨y,yv,dy⟩:=fn.2.1 d dd
      exact ⟨y,sub y yv,dy⟩
    · intro d dd y yv z zv dy dz
      exact (fn0_function_l K fn).1.2 d y z dy dz
  · intro d Y y dY dy
    obtain ⟨S,ds,yr⟩:=car d Y dY
    obtain ⟨T,seed⟩:=seed_exists Z S x
    have la := (vp_direct_local_read Z cfFn ds seed).mp (local' d y dy)
    have yv: M.mem y V:=(fn0_function_l K fn).output_mem_of_pairMember dy
    exact (vp_direct_carrier_member Z cfFn ds seed ⟨S,ds,yr⟩).mpr ⟨sub y yv,la⟩

include Z in
theorem vp_class_value_exists {w cf x D A a U o f:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (sec:VpClassSection cf x D f):
    ∃b,VpClassValue Z cf x D a U o f b := by
  obtain ⟨V,fn,loc⟩:=sec
  obtain ⟨P,pr⟩:=KP.exists_pair K V o
  obtain ⟨η,W,lev,pw⟩:=ZF.v_cover_l J Z P
  have wt:=v_transitive_l J lev
  have vw:M.mem V W:=wt P pw V ((pr V).mpr (.inl rfl))
  have ow:M.mem o W:=wt P pw o ((pr o).mpr (.inr rfl))
  obtain ⟨C,F,X,Q,h,B,sys,car⟩:=vp_direct_system_exists Z base.hw base.xf base.pair base.cfFn base.ord base.dc base.ultra base.cc wt ow base.oe
  have fx:=vp_class_sections_in Z base.cfFn sys car (wt V vw) fn loc
  obtain ⟨b,bb,fb⟩:=sys.read.total f fx
  exact ⟨b,W,C,F,X,Q,h,B,wt,ow,sys,car,fb⟩

#print axioms vp_class_value_section
#print axioms vp_class_sections_in
#print axioms vp_class_value_exists
end UltimateL.RouteCol

