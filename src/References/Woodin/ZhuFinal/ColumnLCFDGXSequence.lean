import ColumnLCFDGXPrefix
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem gx_certificate_sequence {w R Ar J idx z o F Q H c len:M.Domain}
    (hw:M.IsOmega w)
    (supply:∀n L,M.mem n w→M.IsSetFunctionFromTo I L n R→
      ∃r,LCGXCertChoice C w R Ar J idx z o F Q H c len L r):
    ∃G,M.IsSetFunctionFromTo I G w R∧∀i r,Rd_entry_d i r G→
      ∃L,M.IsRestrictionOf I L G i∧LCGXCertChoice C w R Ar J idx z o F Q H c len L r:=by
  obtain ⟨X,xr⟩:=history_space Z w R (hw.isOrdinal K)
  let φ:BinarySchema 12:=⟨closedₛ lcGXCertChoice_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest⟩
  let ρ:Env M 12:=⟨fun i=>[w,R,Ar,J,idx,z,o,F,Q,H,c,len].get i,fun _=>w⟩
  have read L r:φ.denote ρ L r↔LCGXCertChoice C w R Ar J idx z o F Q H c len L r:=by
    simp only [φ,ρ,schema_eval,lcGXCertChoice_sat_l C];rfl
  obtain ⟨Y,V,vf,vr⟩:=ZFC.collect_choice_l I C φ ρ X (fun L lx=>by
    obtain ⟨n,nw,lf⟩:=(xr L).mp lx
    obtain ⟨r,cr⟩:=supply n L nw lf
    exact ⟨r,(read L r).mpr cr⟩)
  have vrf:M.IsSetFunctionFromTo I V X R:=⟨vf.1,vf.2.1,fun L lx=>by
    obtain ⟨r,ry,lr⟩:=vf.2.2 L lx
    exact ⟨r,((read L r).mp (vr L r lr)).1,lr⟩⟩
  let ψ:BinarySchema 1:=⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let η:Env M 1:=⟨fun _=>V,fun _=>V⟩
  have test L r:ψ.denote η L r↔Rd_entry_d L r V:=by
    simp only [ψ,η,schema_eval,rd_entry0_sat_l Z.1];rfl
  have total:M.IsClassFunctionOnSequencesInBelow I (ψ.denote η) w R:=by
    rintro L ⟨_,n,nw,_,lf⟩
    obtain ⟨r,rr,lr⟩:=vrf.2.2 L ((xr L).mpr ⟨n,nw,lf⟩)
    exact ⟨r,(test L r).mpr lr,fun r' r't=>vrf.1.2 L r' r ((test L r').mp r't) lr⟩
  have maps:M.MapsSequencesInBelowInto I (ψ.denote η) w R:=by
    rintro L r ⟨_,n,nw,_,lf⟩ lr
    exact vrf.output_mem_of_pairMember ((test L r).mp lr)
  obtain ⟨G,rec,unique⟩:=ZF.recursiveSequenceIn_existsUnique Z I η ψ (hw.isOrdinal K) total maps
  refine ⟨G,rec.1.2,?_⟩
  intro i r ir
  have iw:=rec.1.2.input_mem_of_pairMember ir
  obtain ⟨L,lr,step⟩:=rec.2 i iw r ir
  exact ⟨L,lr,(read L r).mp (vr L r ((test L r).mp step))⟩

theorem gx_prefix_match_transfer {w R Ar J p v n L x:M.Domain}
    (pcode:LCGXPrefixCode (M:=M) w R Ar J p n L)
    (vread:∀i,M.mem i n→∀r,M.mem r R→(VpSequenceRead (M:=M) w Ar J v i r↔Rd_entry_d i r L)):
    LCGXPrefixMatch (M:=M) w R Ar J p n x↔LCGXPrefixMatch (M:=M) w R Ar J v n x:=by
  exact ⟨fun h i in' r rr rd=>h i in' r rr ((pcode.2 i in' r rr).mpr ((vread i in' r rr).mp rd)),
    fun h i in' r rr rd=>h i in' r rr ((vread i in' r rr).mpr ((pcode.2 i in' r rr).mp rd))⟩

include C in
theorem gx_output_prefix_transfer {w R Ar J idx z o F p v n L r:M.Domain}
    (pcode:LCGXPrefixCode (M:=M) w R Ar J p n L)
    (vread:∀i,M.mem i n→∀r,M.mem r R→(VpSequenceRead (M:=M) w Ar J v i r↔Rd_entry_d i r L))
    (out:LCGXCountedOutput C w R Ar J idx z o F v n r):
    LCGXCountedOutput C w R Ar J idx z o F p n r:=by
  obtain ⟨rr,a,ar,x,xr,y,yr,spl,lh⟩:=out
  refine ⟨rr,a,ar,x,xr,y,yr,spl,?_⟩
  rcases lh with l|h
  · obtain ⟨σ,row,fol,m,rd⟩:=l
    exact .inl ⟨σ,row,fol,(gx_prefix_match_transfer pcode vread).mpr m,rd⟩
  · obtain ⟨σ,row,fol,m,rd⟩:=h
    exact .inr ⟨σ,row,fol,(gx_prefix_match_transfer pcode vread).mpr m,rd⟩

theorem gx_common_challenge {w R θ Ar J idx z o F Pack c:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (supply:∀n L,M.mem n w→M.IsSetFunctionFromTo I L n R→
      ∃r,LCGXCertChoice C w R Ar J idx z o F T.Q T.H c T.len L r):
    ∃v,LCGXTrack (M:=M) w R Ar J T.Q T.H c v∧
      ∀i,M.mem i T.len→∀e b U,LCAt (M:=M) T.H i e b U→
        LCGXTrackIn (M:=M) w R Ar J U v→∀n,M.mem n w→
          ∀r,LCGXCountedOutput C w R Ar J idx z o F v n r→M.mem r U:=by
  obtain ⟨G,gf,rec⟩:=gx_certificate_sequence C real.1 supply
  have legit:LCGXPrefixLegal (M:=M) T.Q T.H c G:=by
    intro i r ir
    obtain ⟨L,lr,cert⟩:=rec i r ir
    exact cert.2.1
  obtain ⟨v,vr,read⟩:=vp_real_sequence_code Z real prod inj gf
  refine ⟨v,⟨vr,fun i iw r rr rd=>legit i r ((read i r iw rr).mpr rd)⟩,?_⟩
  intro i ii e b U at' vin n nw r out
  obtain ⟨a,ar,na⟩:=gf.2.2 n nw
  obtain ⟨L,lr,cert⟩:=rec n a na
  have lf:=restrict_fn C (real.1.isOrdinal K) nw gf lr
  have legal:LCGXPrefixLegal (M:=M) T.Q T.H c L:=fun j s js=>legit j s ((lr.2 j s).mp js).2
  obtain ⟨p,pc,step⟩:=cert.2.2 n nw (fn0_of_function_l K lf) legal
  have vread j (jn:M.mem j n) s (sr:M.mem s R):
      VpSequenceRead (M:=M) w Ar J v j s↔Rd_entry_d j s L:=
    (read j s ((real.1.isOrdinal K).transitive n nw j jn) sr).symm.trans
      ⟨fun h=>(lr.2 j s).mpr ⟨jn,h⟩,fun h=>((lr.2 j s).mp h).2⟩
  exact step i ii e b U at' (vin.2 n nw a ar ((read n a nw ar).mp na)) r
    (gx_output_prefix_transfer C pc vread out)

#print axioms gx_certificate_sequence
#print axioms gx_common_challenge
end UltimateL.RouteCol.LCFD
