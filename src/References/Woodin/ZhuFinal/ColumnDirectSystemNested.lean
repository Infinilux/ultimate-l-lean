import ColumnDirectSystem
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

include Z in
theorem vp_direct_section_range {D V F C X V':M.Domain}
    (ff:M.IsSetFunctionFromTo J F D C) (secs:RelSectionSet D F V X)
    (sub:M.MemberSubset V V') (cover:∀d Y,Rd_entry_d d Y F→M.MemberSubset Y V):
    RelSectionSet D F V' X := by
  intro f
  refine (secs f).trans ⟨?_,?_⟩
  · rintro ⟨fn,law⟩
    have rf:=fn0_function_l K fn
    refine ⟨⟨?_,?_⟩,law⟩
    · intro z zf
      obtain ⟨d,dd,y,yv,p,q,px,qxy,pz⟩:=fn.1 z zf
      exact ⟨d,dd,y,sub y yv,p,q,px,qxy,pz⟩
    · refine ⟨?_,?_⟩
      · intro d dd
        obtain ⟨y,yv,dy⟩:=fn.2.1 d dd
        exact ⟨y,sub y yv,dy⟩
      · intro d dd y yv z zv dy dz
        exact rf.1.2 d y z dy dz
  · rintro ⟨fn,law⟩
    have rf:=fn0_function_l K fn
    have out d y (dd:M.mem d D) (dy:Rd_entry_d d y f):M.mem y V:=by
      obtain ⟨Y,_,dY⟩:=ff.2.2 d dd
      exact cover d Y dY y (law d Y y dY dy)
    refine ⟨⟨?_,?_⟩,law⟩
    · intro z zf
      obtain ⟨d,dd,y,yv,p,q,px,qxy,pz⟩:=fn.1 z zf
      have dy:Rd_entry_d d y f:=⟨z,⟨p,q,px,qxy,pz⟩,zf⟩
      exact ⟨d,dd,y,out d y dd dy,p,q,px,qxy,pz⟩
    · refine ⟨?_,?_⟩
      · intro d dd
        obtain ⟨y,_,dy⟩:=fn.2.1 d dd
        exact ⟨y,out d y dd dy,dy⟩
      · intro d dd y yv z zv dy dz
        exact rf.1.2 d y z dy dz

include Z in
theorem vp_direct_system_nested {D U V V' F F' X X' a o C C' Q Q' h h' B B' cf x A:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (s:VpDirectSystem Z D U V F X a o C Q h B)
    (s':VpDirectSystem Z D U V' F' X' a o C' Q' h' B')
    (one:∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y)
    (two:∀d Y,Rd_entry_d d Y F'→VpPacketCarrier cf x V' d Y)
    (sub:M.MemberSubset V V'):
    M.MemberSubset B B'∧
      ∀f a b,M.mem f X→VpDirectValue Q h f a→VpDirectValue Q' h' f b→a=b := by
  have secs:=vp_direct_section_range Z s.fn s.secs sub s.cover
  exact vp_direct_nested_stable Z s.ultra s.fn secs s'.secs
    (fun d Y dy y yy=>sub y (s.cover d Y dy y yy)) s.trans s.zero
    (fun d T T' dt dt'=>vp_direct_carrier_subset Z cfFn sub (one d T dt) (two d T' dt')) s.read s'.read

#print axioms vp_direct_section_range
#print axioms vp_direct_system_nested
end UltimateL.RouteCol

