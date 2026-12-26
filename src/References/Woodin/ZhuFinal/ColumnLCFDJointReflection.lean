import ColumnLCFDJointTest
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Joint exact reflection for the two subsets and one function used
in 5.32. All three programs are interpreted in the SAME coherent
prefix; every local output is a true restriction of its top parameter. -/
theorem gx_actual_joint_reflection {w R θ Ar J Pack D D0 ext A P a b t u extra F G U
    h E1 E2 B0 B1 B2 e0 e1 e2 v c Tfin z o:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pad:KPair_d M D D0 ext)
    (packet:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (ψ:UnarySchema 8)
    (deck:∀r,M.mem r R→∃q,M.mem q R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) q↔
      Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) (joint_test_formula ψ)))
    (global:LCScopedCoding C w R A T.H T.κ P a b t u F G U)
    (ff:M.IsSetFunction I F)
    (hf:M.IsSetFunctionFromTo I h T.κ T.κ)
    (s1:M.MemberSubset E1 T.κ) (s2:M.MemberSubset E2 T.κ)
    (e0r:M.mem e0 R) (e1r:M.mem e1 R) (e2r:M.mem e2 R) (vr:M.mem v R) (ct:M.mem c θ)
    (test0:LCFunctionTest C w R T.κ F h B0)
    (test1:VpBitTest Z w R T.κ F a E1 B1) (test2:VpBitTest Z w R T.κ F a E2 B2)
    (safe0:GhSafe (M:=M) R U B0 e0) (safe1:GhSafe (M:=M) R U B1 e1) (safe2:GhSafe (M:=M) R U B2 e2)
    (hit0:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e0 i)
    (hit1:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e1 i)
    (hit2:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e2 i)
    (space:Fseq_space_d I w w Tfin)
    (truth:ψ.denote (⟨fun i=>[T.κ,c,v,extra,T.H,D,E1,E2].get i,fun _=>D⟩:Env M 8) h):
    ∃B,M.MemberSubset B T.len∧LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∃h' E1' E2',M.IsSetFunctionFromTo I h' s.a s.a∧M.IsRestrictionOf I h' h s.a∧
          (∀α,M.mem α E1'↔M.mem α s.a∧M.mem α E1)∧
          (∀α,M.mem α E2'↔M.mem α s.a∧M.mem α E2)∧
          ψ.denote (⟨fun j=>[s.a,s.c,v,extra,s.pre,D,E1',E2'].get j,fun _=>D⟩:Env M 8) h':=by
  obtain ⟨p2,p2r,spl2⟩:=gh_split_pair Z real e2r vr
  obtain ⟨p1,p1r,spl1⟩:=gh_split_pair Z real e1r p2r
  obtain ⟨r,rr,spl0⟩:=gh_split_pair Z real e0r p1r
  have dec0:=function_code_original_decode C real ff hf global.2.2.1 test0 safe0 hit0
  have dec1:=bit_code_original_decode C real ff s1 global.2.2.1 test1 safe1 hit1
  have dec2:=bit_code_original_decode C real ff s2 global.2.2.1 test2 safe2 hit2
  have jt:Formula.satisfies (⟨fun i=>[r,T.H,c,D].get i,fun _=>D⟩:Env M 4) (joint_test_formula ψ):=
    (joint_test_read C ψ ..).mpr ⟨T.κ,h,E1,E2,v,extra,
      ⟨D0,ext,w,R,θ,A,P,a,b,t,u,e0,e1,e2,p1,p2,F,G,U,pad,packet,T.kθ,
        e0r,e1r,e2r,vr,spl0,spl1,spl2,global,dec0,dec1,dec2⟩,truth⟩
  obtain ⟨q,qr,read⟩:=deck r rr
  obtain ⟨s0,s0r,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have q0:LCQuery (M:=M) T.Q T.H c s0:=(T.query ..).mpr ⟨hx,ct,s0r,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr jt⟩)⟩
  obtainₛ B,br:=⟪i∈T.len | ∃e c0 U0,LCAt(T.H,i,e,c0,U0)∧s0∈U0⟫
  have bs:M.MemberSubset B T.len:=fun i ib=>((br i).mp ib).1
  refine ⟨B,bs,gx_reflection_large C T real prod inj ct space s0r q0 bs
    (fun i ii e c0 U0 at' ru=>(br i).mpr ⟨ii,e,c0,U0,at',ru⟩),?_⟩
  intro i ib s
  have ii:=bs i ib
  obtain ⟨e,c0,U0,at',ru⟩:=((br i).mp ib).2
  obtain ⟨_,_,ue⟩:=stamped_at_unique C T.hf.1 at' s.at'
  have qr':LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp ((s.query s0).mp (ue ▸ ru)).2).2.2.2
  have sat:Formula.satisfies (⟨fun j=>[r,s.pre,s.c,D].get j,fun _=>D⟩:Env M 4) (joint_test_formula ψ):=
    (read s.pre s.c (fixed_prefix_in C T ii s) s.cθ).mp ((T.base ..).mp qr').2.2.2
  obtain ⟨δ,h',E1',E2',v',extra',joint,truth'⟩:=(joint_test_read C ψ ..).mp sat
  obtain ⟨D0',ext',w',R',θ',A',P',a',b',t',u',e0',e1',e2',p1',p2',F',G',U',pad',pkt',δθ,
    _,_,_,_,sp0,sp1,sp2,small,dc0,dc1,dc2⟩:=joint
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C packet pkt'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl0 sp0
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl1 sp1
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl2 sp2
  obtain rfl:=clock_compare C ctx.oθ δθ s.aθ small.1 s.clock
  obtain ⟨fr,_,us⟩:=scoped_coding_restrict C ctx ii s.aθ s.prev small global
  have fs:∀x α,Rd_entry_d x α F'→Rd_entry_d x α F:=fun x α h=>((fr x α).mp h).1
  exact ⟨h',E1',E2',dc0.1,function_code_decoded_exact C real ff hf fs us test0 safe0 dc0,
    bit_code_decoded_exact C real ff fs us small.2.2.1 test1 safe1 dc1,
    bit_code_decoded_exact C real ff fs us small.2.2.1 test2 safe2 dc2,truth'⟩

#print axioms gx_actual_joint_reflection
end UltimateL.RouteCol.LCFD
