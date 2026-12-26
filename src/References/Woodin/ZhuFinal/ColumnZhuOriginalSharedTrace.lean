import ColumnZhuCheckedTraceGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 5500000

include Z W ZE in
theorem zhu_checked_deck_alignment (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}(d:ZhuCheckedCertDeck Z w U z)(d':ZhuCheckedCertDeck W w' U' z')
    (io:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧i.map a₀=a)
    (jo:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧j.map a₀=a)
    (uw:i.map U=j.map U'):
    ZhuCheckedCertAlignment Z W i j d d':=by
  have idc:=zhu_deck_decode_image Z ZE i io d.decode
  have jdc:=zhu_deck_decode_image W ZE j jo d'.decode
  obtain ⟨hw,la,p,q,c,f,t,np,o,cr,cd⟩:=zhu_deck_decode_unique ZE (uw▸idc) jdc
  exact ⟨hw,la,p,q,c,f,t,np,o,cr,cd⟩

theorem zhu_trace_frames_eq {d:ZhuJointCertDeck M Z}(p q:ZhuTraceFrame Z d)
    (ha:p.H=q.H)(hb:p.h=q.h)(rc:p.R=q.R):p=q:=by
  cases p
  cases q
  simp only at ha hb rc
  subst_vars
  rfl

theorem zhu_trace_frame_equiv_of_eq {d d':ZhuJointCertDeck M Z}(same:d=d')
    (p:ZhuTraceFrame Z d)(q:ZhuTraceFrame Z d')
    (ha:p.H=q.H)(hb:p.h=q.h)(rc:p.R=q.R):
    (∀β X,ZhuTraceFrame.Body Z p β X↔ZhuTraceFrame.Body Z q β X)∧
    (∀b a,ZhuJointCertDeck.Hit Z d b a↔ZhuJointCertDeck.Hit Z d' b a):=by
  subst d'
  obtain rfl:=zhu_trace_frames_eq Z p q ha hb rc
  exact ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩

include Z W ZE in
/-- Actual success and earlier-rank coverage at the common literal
generator depend only on the fixed checked ordinal code and fixed
shared H,h,R. They can be used in the source upper generic deck
without assuming its other reals or other sets agree. -/
theorem zhu_original_shared_trace (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}(d:ZhuCheckedCertDeck Z w U z)(d':ZhuCheckedCertDeck W w' U' z')
    (io:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧i.map a₀=a)
    (jo:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧j.map a₀=a)
    (uw:i.map U=j.map U')
    {r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (i.map w) (i.map w))
    (rr':E.IsSetFunctionFromTo JE r (j.map w') (j.map w'))
    (p:ZhuTraceFrame ZE (d.image Z ZE i rr))
    (q:ZhuTraceFrame ZE (d'.image W ZE j rr'))
    (ha:p.H=q.H)(hb:p.h=q.h)(rc:p.R=q.R)
    :
    (∀β X,ZhuTraceFrame.Body ZE p β X↔ZhuTraceFrame.Body ZE q β X)∧
    (∀b a,ZhuJointCertDeck.Hit ZE (d.image Z ZE i rr) b a↔ZhuJointCertDeck.Hit ZE (d'.image W ZE j rr') b a):=by
  have align:=zhu_checked_deck_alignment Z W ZE i j d d' io jo uw
  have same:=zhu_checked_images_align Z W ZE i j d d' align rr rr'
  exact zhu_trace_frame_equiv_of_eq ZE same p q ha hb rc

#print axioms zhu_checked_deck_alignment
#print axioms zhu_original_shared_trace
end UltimateL.RouteCol
