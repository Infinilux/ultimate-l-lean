import ColumnLCFDGXActualData
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 16000000

/-- Actual local nonprincipal countably complete ultrafilter below the
local Hartogs of the degree, in the ambient HOD_p. The only strategic
input is one move of the original finite strategic game. All mixed
query semantics, real codes, ordinal clock, and safe responses are
constructed, not assumed. This does not yet assert strongness/Woodin. -/
theorem actual_local_hod_cc_measure {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (cap:∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T0):
    let N:=hb_model_l Z p
    ∃ v0 len θ0 U:N.Domain,v0.val=w∧N.IsOmega v0∧N.IsOrdinal θ0∧N.mem len θ0∧N.IsOrdinal len∧
      Maximal_d len U∧FilterZF.Cc_d v0 len U∧(∀i,N.mem i len→∃B,N.mem B U∧¬N.mem i B)∧
      (∃B:(hb_model_l Z q).Domain,B.val=d∧∃θ:(hb_model_l Z q).Domain,θ.val=θ0.val∧
        (hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B):=by
  intro N
  let H:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap H M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,B,θ,vw,dd,br,_,hart,reg,_,hit,_⟩:=vp_hod_od_theta Z real ad dc ord xr deg pair cap so do' po
  have θM:M.IsOrdinal θ.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp hart.1
  have vM:M.IsOrdinal v.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (br.1.isOrdinal (ZF.modelsKP W))
  have vo:Ob_d p v.val:=ob_ordinal_l Z p vM
  have bo:Ob_d p B.val:=dd.symm ▸ do'
  have θo:Ob_d p θ.val:=ob_ordinal_l Z p θM
  obtain ⟨A,ao,af,adom,_,rows⟩:=vp_norm_table_local Z po bo hart.1 (dd.symm ▸ hit)
  obtain ⟨_,_,_,vθ,_,_,_,lim⟩:=vp_hartogs_rank_parameters C br hart
  obtain ⟨basis,bValid,_,to',_,_,_,_⟩:=vp_hod_arithmetic_basis (p:=p) Z br
  have eq:basis.w=v:=bValid.reals.1.eq_l W.1 br.1
  have finite:Fseq_space_d J v v basis.T:=eq ▸ bValid.finite
  have tt:basis.T.val=T0:=Z.1.eq_of_same_members _ _ fun s=>
    (finite_natural_space_image Z W e br.1 finite s).trans (vw.symm ▸ space s).symm
  obtain ⟨Ar,J0,prod,inj,aro,jo⟩:=vp_hod_omega_index (p:=p) Z br.1
  obtain ⟨idx,num,io⟩:=local_gs_number_od Z real ord xr deg pair so do' br finite vo to'
  obtain ⟨z,ze,zw⟩:=br.1.1.1
  obtain ⟨o,suc,ow⟩:=br.1.1.2 z zw
  have ne:z≠o:=fun h=>KP.mem_irrefl_d (ZF.modelsKP W) z (h.symm ▸ suc.predecessor_mem)
  have zo:Ob_d p z.val:=ob_ordinal_l Z p (vM.mem zw)
  have oo:Ob_d p o.val:=ob_ordinal_l Z p (vM.mem ow)
  obtain ⟨P,a,b,t,u,U,_,_,_,_,pO,aO,bO,tO,uO,_⟩:=
    local_program_chart_canonical Z real ord xr deg pair so do' v B θ A dd br θo ao
  obtain ⟨extra,arith⟩:=gx_arithmetic_exists C Ar J0 idx z o
  have eo:=local_gx_arithmetic_od Z arith aro jo io zo oo
  obtain ⟨D,pack⟩:=program_packet_exists C v B θ A P a b t u extra
  have dO:=local_program_packet_od Z pack ⟨vo,bo,θo,ao,pO,aO,bO,tO,uO,eo⟩
  let tests:List Lr_formula:=[⟨4,gx_true_formula,gx_true_closed⟩,⟨4,clock_named_formula,clock_named_closed⟩,
    ⟨4,counted_child_formula,counted_child_closed⟩]
  obtain ⟨Pack,T,po',ho,qo,fo,normals,instrs⟩:=local_mixed_reflection_od Z real ord xr deg pair so do' tests br hart reg lim.2
    ⟨dO,θo,bo,vo,aro,jo⟩
  have ct:H.mem z θ:=hart.1.transitive v vθ z zw
  obtain ⟨h,hf,hr⟩:=ZF.exists_constantFunction W J (source:=v) zw
  have hB:H.mem h B:=(br.2 h).mpr hf
  obtain ⟨r,rr,normal⟩:=normals gx_true_formula gx_true_closed (by simp [tests]) h hB
  obtain ⟨d0,dr,single⟩:=single_query W br prod inj rr
  have hx:H.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have dq:LCQuery (M:=H) T.Q T.H z d0:=
    (T.query ..).mpr ⟨hx,ct,dr,(single ..).mpr ((T.base ..).mpr ⟨hx,ct,rr,
      (normal T.H z hx ct).mpr (gx_true_read _)⟩)⟩
  have ctx:CoherentContext C θ B T.P T.H T.len T.κ A:=
    ⟨hart.1,T.kθ,hart.1.mem T.lt,T.recordSpace,T.hf,T.clock,T.first,af,adom,rows⟩
  have lenM:M.IsOrdinal T.len.val:=θM.mem T.lt
  have lenO:Ob_d p T.len.val:=ob_ordinal_l Z p lenM
  have od:∀i:Fin 11,Ob_d p ([v,B,Ar,J0,T.Q,T.H,z,T.len,basis.T,z,o].get i).val:=
    (Fin.cases vo (Fin.cases bo (Fin.cases aro (Fin.cases jo (Fin.cases qo (Fin.cases ho (Fin.cases zo (Fin.cases lenO (Fin.cases to' (Fin.cases zo (Fin.cases oo (fun i=>i.elim0))))))))))))
  obtain ⟨v0,len0,μ,v0w,v0ω,lenEq,lenOrd,ultra,cc,np⟩:=local_gx_hod_measure Z real ord xr deg pair so do' po no space T vw dd tt br prod inj finite num
    pack arith zw ow ne ct dr dq ctx od
    (instrs counted_child_formula counted_child_closed (by simp [tests]))
    (normals clock_named_formula clock_named_closed (by simp [tests]))
  let θ0:N.Domain:=⟨θ.val,ha_ordinal_l Z false p θM⟩
  let V:=hb_model_zf_l Z p
  let j:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have θord:N.IsOrdinal θ0:=(image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP V) K).mpr θM
  have lθ:N.mem len0 θ0:=show M.mem len0.val θ.val from lenEq.symm ▸ T.lt
  exact ⟨v0,len0,θ0,μ,v0w,v0ω,θord,lθ,lenOrd,ultra,cc,np,B,dd,θ,rfl,hart⟩

#print axioms actual_local_hod_cc_measure
end UltimateL.RouteCol.LCFD
