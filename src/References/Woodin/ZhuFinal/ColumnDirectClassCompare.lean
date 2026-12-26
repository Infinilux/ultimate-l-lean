import ColumnDirectClassValue
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_direct_system_extend {D U V V' F F' X X' a o C C' Q Q' h h' B B' cf x A:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (s:VpDirectSystem Z D U V F X a o C Q h B)
    (s':VpDirectSystem Z D U V' F' X' a o C' Q' h' B')
    (one:∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y)
    (two:∀d Y,Rd_entry_d d Y F'→VpPacketCarrier cf x V' d Y)
    (sub:M.MemberSubset V V'):
    ∀f b,VpDirectValue Q h f b→VpDirectValue Q' h' f b := by
  intro f b fb
  have secs:=vp_direct_section_range Z s.fn s.secs sub s.cover
  obtain ⟨sx,down⟩:=vp_direct_nested_sections Z s.ultra s.fn secs s'.secs
    (fun d Y dy y yy=>sub y (s.cover d Y dy y yy)) s.trans s.zero
    (fun d T T' dt dt'=>vp_direct_carrier_subset Z cfFn sub (one d T dt) (two d T' dt'))
  have fx: M.mem f X:=(s.read.bounds f b fb).1
  obtain ⟨c,_,fc⟩:=s'.read.total f (sx f fx)
  have eq := (vp_direct_system_nested Z cfFn s s' one two sub).2 f b c fx fb fc
  exact eq.symm ▸ fc

include Z in
theorem vp_class_common_system {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    {n:Nat} (fs ss:Fin n→M.Domain)
    (vals:∀i,VpClassValue Z cf x D a U o (fs i) (ss i)):
    ∃V C F X Q h B,M.TransitiveSet V∧M.mem o V∧
      VpDirectSystem Z D U V F X a o C Q h B∧
      (∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y)∧
      ∀i,VpDirectValue Q h (fs i) (ss i) := by
  induction n with
  | zero =>
    obtain ⟨η,V,lev,ov⟩:=ZF.v_cover_l J Z o
    have vt:=v_transitive_l J lev
    obtain ⟨C,F,X,Q,h,B,sys,car⟩:=vp_direct_system_exists Z base.hw base.xf base.pair base.cfFn base.ord base.dc base.ultra base.cc vt ov base.oe
    exact ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,fun i=>i.elim0⟩
  | succ n ih =>
    obtain ⟨V,C,F,X,Q,h,B,vt,ov,s,one,tail⟩:=ih (fun i=>fs i.succ) (fun i=>ss i.succ) (fun i=>vals i.succ)
    obtain ⟨W,C',F',X',Q',h',B',wt,ow,s',two,head⟩:=vals 0
    obtain ⟨V',vr⟩:=KP.exists_unionOfTwo K V W
    have v't:M.TransitiveSet V':=by
      intro a av b ba
      rcases (vr a).mp av with av|aw
      · exact (vr b).mpr (.inl (vt a av b ba))
      · exact (vr b).mpr (.inr (wt a aw b ba))
    have o':M.mem o V':=(vr o).mpr (.inl ov)
    obtain ⟨C'',F'',X'',Q'',h'',B'',sys,car⟩:=vp_direct_system_exists Z base.hw base.xf base.pair base.cfFn base.ord base.dc base.ultra base.cc v't o' base.oe
    refine ⟨V',C'',F'',X'',Q'',h'',B'',v't,o',sys,car,?_⟩
    have hh:=vp_direct_system_extend Z base.cfFn s' sys two car (fun y yw=>(vr y).mpr (.inr yw)) _ _ head
    have tt i:=vp_direct_system_extend Z base.cfFn s sys one car (fun y yv=>(vr y).mpr (.inl yv)) _ _ (tail i)
    exact Fin.cases hh tt

include Z in
theorem vp_class_value_compare {w cf x D A a U o f g b c:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    (fb:VpClassValue Z cf x D a U o f b) (gc:VpClassValue Z cf x D a U o g c):
    (b=c↔RelEq U f g)∧(M.mem b c↔RelLt U f g) := by
  obtain ⟨V,C,F,X,Q,h,B,vt,ov,sys,car,vals⟩:=
    vp_class_common_system Z base (fun i:Fin 2=>[f,g].get i) (fun i:Fin 2=>[b,c].get i)
      (Fin.cases fb (Fin.cases gc (fun i=>i.elim0)))
  exact ⟨(sys.read.eq_read f g b c (vals 0) (vals 1)).symm,
    (sys.read.mem_read f g b c (vals 0) (vals 1)).symm⟩

include Z in
theorem vp_class_value_unique {w cf x D A a U o f b c:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    (fb:VpClassValue Z cf x D a U o f b) (fc:VpClassValue Z cf x D a U o f c):b=c := by
  have sec:=vp_class_value_section Z fb
  obtain ⟨V,fn,loc⟩:=sec
  exact (vp_class_value_compare Z base fb fc).1.mpr (relEq_refl Z base.ultra.1 (fn0_function_l K fn))

#print axioms vp_direct_system_extend
#print axioms vp_class_common_system
#print axioms vp_class_value_compare
#print axioms vp_class_value_unique
end UltimateL.RouteCol

