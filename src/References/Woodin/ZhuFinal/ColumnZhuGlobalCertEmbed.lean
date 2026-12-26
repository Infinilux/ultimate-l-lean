import ColumnZhuCountedRankBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

structure ZhuCertLift (w Λ P Q C Λ' P' Q' C' f ep eq ec:M.Domain):Prop where
  p:CoordInj Z w Λ Λ' P P' f ep
  q:CoordInj Z w P P' Q Q' ep eq
  c:CoordInj Z w Q Q' C C' eq ec

include Z in
theorem zhu_cert_lift_exists {w Λ P Q C cr cd Λ' P' Q' C' cr' cd' f:M.Domain}
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (fi:M.IsSetInjectionFromTo J f Λ Λ'):
    ∃ ep eq ec,ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec:=by
  obtain ⟨ep,p⟩:=exists_coord_inj Z old.pairP new.pairP fi
  obtain ⟨eq,q⟩:=exists_coord_inj Z old.pairQ new.pairQ p.inj
  obtain ⟨ec,c⟩:=exists_coord_inj Z old.pairC new.pairC q.inj
  exact ⟨ep,eq,ec,p,q,c⟩

include Z in
theorem zhu_cert_lift_letters {w Λ P Q C cr cd Λ' P' Q' C' cr' cd' f ep eq ec:M.Domain}
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    {v v':M.Domain}(vv:Rd_entry_d v v' ec):
    (∀r,Rd_entry_d v r cr↔Rd_entry_d v' r cr')∧
    (∀d,Rd_entry_d v d cd↔Rd_entry_d v' d cd'):=by
  obtain ⟨vc,v'c,y,q,q',vyq,vyq',qq⟩:=(lift.c.graph v v').mp vv
  obtain ⟨_,_,r,p,p',qrp,qrp',pp⟩:=(lift.q.graph q q').mp qq
  obtain ⟨_,_,d,l,l',pdl,pdl',_⟩:=(lift.p.graph p p').mp pp
  have r1:Rd_entry_d v r cr:=(old.rRead v r).mpr ⟨vc,y,q,p,vyq,qrp⟩
  have r2:Rd_entry_d v' r cr':=(new.rRead v' r).mpr ⟨v'c,y,q',p',vyq',qrp'⟩
  have d1:Rd_entry_d v d cd:=(old.dRead v d).mpr ⟨vc,y,q,r,p,l,vyq,qrp,pdl⟩
  have d2:Rd_entry_d v' d cd':=(new.dRead v' d).mpr ⟨v'c,y,q',r,p',l',vyq',qrp',pdl'⟩
  refine ⟨fun u=>⟨fun h=>old.rFn.1.2 v r u r1 h▸r2,fun h=>new.rFn.1.2 v' r u r2 h▸r1⟩,?_⟩
  exact fun u=>⟨fun h=>old.dFn.1.2 v d u d1 h▸d2,fun h=>new.dFn.1.2 v' d u d2 h▸d1⟩

include Z in
/-- Literal arithmetic certificate tracks are fixed by the ordinal-label
embedding; neither marked real nor its actual diagram rank changes. -/
theorem zhu_cert_lift_read {w Λ P Q C cr cd Λ' P' Q' C' cr' cd' f ep eq ec:M.Domain}
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    {b b' y r d:M.Domain}(bf:M.IsSetFunctionFromTo J b w C)
    (br:Fseq_recode_d J ec b b')
    (yp:M.IsLeftFunctionProjection J y b w w)
    (rp:Fseq_recode_d J cr b r)(dp:Fseq_recode_d J cd b d):
    M.IsLeftFunctionProjection J y b' w w∧Fseq_recode_d J cr' b' r∧Fseq_recode_d J cd' b' d:=by
  have left:M.IsLeftFunctionProjection J y b' w w:=by
    refine ⟨yp.1,fun i a=>(yp.2 i a).trans ⟨?_,?_⟩⟩
    · rintro ⟨p,q,ip,pq⟩
      obtain ⟨p',_,pp'⟩:=lift.c.inj.1.2.2 p (bf.output_mem_of_pairMember ip)
      obtain ⟨_,_,a',q',q'',pq',p'q'',_⟩:=(lift.c.graph p p').mp pp'
      obtain ⟨rfl,rfl⟩:=J.injective pq pq'
      exact ⟨p',q'',(br.2 i p').mpr ⟨p,ip,pp'⟩,p'q''⟩
    · rintro ⟨p',q,ip',pq⟩
      obtain ⟨p,ip,pp'⟩:=(br.2 i p').mp ip'
      obtain ⟨_,_,a',q',q'',pq',p'q'',_⟩:=(lift.c.graph p p').mp pp'
      obtain ⟨rfl,rfl⟩:=J.injective pq p'q''
      exact ⟨p,q',ip,pq'⟩
  have preserve {L L' v:M.Domain} (read:∀p p',Rd_entry_d p p' ec→∀u,Rd_entry_d p u L↔Rd_entry_d p' u L')
      (rec:Fseq_recode_d J L b v):Fseq_recode_d J L' b' v:=by
    refine ⟨rec.1,fun i u=>(rec.2 i u).trans ⟨?_,?_⟩⟩
    · rintro ⟨p,ip,pu⟩
      obtain ⟨p',_,pp'⟩:=lift.c.inj.1.2.2 p (bf.output_mem_of_pairMember ip)
      exact ⟨p',(br.2 i p').mpr ⟨p,ip,pp'⟩,(read p p' pp' u).mp pu⟩
    · rintro ⟨p',ip',p'u⟩
      obtain ⟨p,ip,pp'⟩:=(br.2 i p').mp ip'
      exact ⟨p,ip,(read p p' pp' u).mpr p'u⟩
  exact ⟨left,preserve (fun p p' pp'=> (zhu_cert_lift_letters Z old new lift pp').1) rp,
    preserve (fun p p' pp'=>(zhu_cert_lift_letters Z old new lift pp').2) dp⟩

#print axioms zhu_cert_lift_exists
#print axioms zhu_cert_lift_letters
#print axioms zhu_cert_lift_read
end UltimateL.RouteCol
