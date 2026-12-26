import ColumnZhuGlobalCertEmbed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Actual source branch transported along an ordinal-letter injection.
Literal y,r,d survive; the image tree need only be a subtree of the
target, not exhaust it. -/
theorem zhu_global_cert_push {w Λ P Q C cr cd F T Λ' P' Q' C' cr' cd' F' T' f ep eq ec:M.Domain}
    (hw:M.IsOmega w)
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    (fs:Fseq_space_d J w C F)(fs':Fseq_space_d J w C' F')
    (tree:Tree_d F T)
    (nodes:∀r s,M.mem r T→M.mem s F'→Fseq_recode_d J ec r s→M.mem s T')
    {y r d:M.Domain}(hit:ZhuGlobalCertAt Z w C F T cr cd y r d):
    ZhuGlobalCertAt Z w C' F' T' cr' cd' y r d:=by
  obtain ⟨b,bf,bt,yp,rf,df,rp,dp⟩:=hit
  obtain ⟨b',bf',rec⟩:=ZF.fseq_compose_l J Z lift.c.inj.1 bf
  have ow:=hw.isOrdinal K
  have bt':Branch_d F' T' b':=by
    apply (tree_branch_l J Z hw fs' bf').mpr
    intro n hn
    obtain ⟨t,ht,cut⟩:=(tree_branch_l J Z hw fs bf).mp bt n hn
    obtain ⟨m,_,tf⟩:=(fs t).mp (tree.1 t ht)
    have eq:m=n:=tf.2.1.eq Z.1 (cut.isSetFunctionFromTo bf (ow.transitive.memberSubset hn)).2.1
    subst m
    obtain ⟨u,uf,tu⟩:=ZF.fseq_compose_l J Z lift.c.inj.1 tf
    have uF:M.mem u F':=(fs' u).mpr ⟨n,hn,uf⟩
    have uT:=nodes t u ht uF tu
    have cut':M.IsRestrictionOf J u b' n:=by
      refine (ds_restrict_iff_l J uf bf'.1).mpr fun z hz=>?_
      obtain ⟨i,p',hc⟩:=uf.1.1 z hz
      obtain ⟨p,ip,pp'⟩:=(tu.2 i p').mp ⟨z,hc,hz⟩
      have ib:Rd_entry_d i p b:=((cut.2 i p).mp ip).2
      obtain ⟨z',hc',hz'⟩:=(rec.2 i p').mpr ⟨p,ib,pp'⟩
      exact J.unique hc' hc▸hz'
    exact ⟨u,uT,cut'⟩
  obtain ⟨yp',rp',dp'⟩:=zhu_cert_lift_read Z old new lift bf rec yp rp dp
  exact ⟨b',bf',bt',yp',rf,df,rp',dp'⟩

include Z in
theorem zhu_global_cert_rank_push {w NP one Λ P Q C cr cd F T Λ' P' Q' C' cr' cd' F' T' f ep eq ec:M.Domain}
    (hw:M.IsOmega w)
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    (fs:Fseq_space_d J w C F)(fs':Fseq_space_d J w C' F')
    (tree:Tree_d F T)
    (nodes:∀r s,M.mem r T→M.mem s F'→Fseq_recode_d J ec r s→M.mem s T')
    {y r a:M.Domain}(hit:ZhuGlobalCertRank Z w NP one C F T cr cd y r a):
    ZhuGlobalCertRank Z w NP one C' F' T' cr' cd' y r a:=by
  obtain ⟨d,cert,rank⟩:=hit
  exact ⟨d,zhu_global_cert_push Z hw old new lift fs fs' tree nodes cert,rank⟩

#print axioms zhu_global_cert_push
#print axioms zhu_global_cert_rank_push
end UltimateL.RouteCol
