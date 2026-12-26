import ColumnLCFDGXClockMeasure
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 16000000

theorem actual_local_hod_clock_measurable {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (cap:∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T0):
    let N:=hb_model_l Z p
    ∃ κ0 θ0:N.Domain,N.mem κ0 θ0∧Measurable_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) κ0∧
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
  obtain ⟨P,a,b,t,u,U,resp,tags,_,_,pO,aO,bO,tO,uO,_⟩:=
    local_program_chart_canonical Z real ord xr deg pair so do' v B θ A dd br θo ao
  obtain ⟨extra,arith⟩:=gx_arithmetic_exists C Ar J0 idx z o
  have eo:=local_gx_arithmetic_od Z arith aro jo io zo oo
  obtain ⟨D,pack⟩:=program_packet_exists C v B θ A P a b t u extra
  have dO:=local_program_packet_od Z pack ⟨vo,bo,θo,ao,pO,aO,bO,tO,uO,eo⟩
  let tests:List Lr_formula:=[⟨4,gx_true_formula,gx_true_closed⟩,⟨4,clock_named_formula,clock_named_closed⟩,
    ⟨4,counted_child_formula,counted_child_closed⟩,⟨4,ranked_child_formula,ranked_child_closed⟩,
    ⟨4,gx_cover_formula,gx_cover_closed⟩]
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
  have κM:M.IsOrdinal T.κ.val:=θM.mem T.kθ
  have κO:Ob_d p T.κ.val:=ob_ordinal_l Z p κM
  obtain ⟨Fp,Gp,Up,sc,ff,onto,prog,fo,go,uo⟩:=local_scoped_coding_od Z real ord xr deg pair so do' br ctx
    ⟨vo,bo,κO,ao,ho,pO,aO,bO,tO,uO⟩
  obtain ⟨v0,len0,κ0,μ,v0w,v0ω,lenEq,lenOrd,ultra,cc,κEq,oκ,complete,np⟩:=local_gx_hod_ranked_measure Z real ord xr deg pair so do' po no space T vw dd tt br prod inj finite num
    pack arith zw ow ne ct dr dq ctx od io κO go uo sc ff onto resp tags prog
    (instrs ranked_child_formula ranked_child_closed (by simp [tests]))
    (normals gx_cover_formula gx_cover_closed (by simp [tests]))
    (instrs counted_child_formula counted_child_closed (by simp [tests]))
    (normals clock_named_formula clock_named_closed (by simp [tests]))
  obtain ⟨f,fi,fod⟩:=local_clock_injection_od Z real ord xr deg pair so do' mixed_schema T ho lenO κO
  have fM:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fi.1
  have fh:Hb_d p f.val:=vp_od_graph_hb Z (ha_ordinal_l Z false p lenM) κM fM fod
  let f0:N.Domain:=⟨f.val,fh⟩
  let θ0:N.Domain:=⟨θ.val,ha_ordinal_l Z false p θM⟩
  let V:=hb_model_zf_l Z p
  let j:FullMap N H:=⟨fun a=>⟨a.val,vp_hb_mono Z po a.val a.property⟩,
    fun a b h=>Subtype.ext (congrArg (fun z:H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have lEq:j.map len0=T.len:=Subtype.ext lenEq
  have kEq:j.map κ0=T.κ:=Subtype.ext κEq
  have fEq:j.map f0=f:=Subtype.ext rfl
  have fiN:N.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP V)) f0 len0 κ0:=by
    refine ⟨function_down W V j (show H.IsSetFunctionFromTo J (j.map f0) (j.map len0) (j.map κ0) from by rw [fEq,lEq,kEq];exact fi.1),?_⟩
    intro a b c ac bc
    have ent1:Rd_entry_d (j.map a) (j.map c) f:=fEq ▸ (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp ac
    have ent2:Rd_entry_d (j.map b) (j.map c) f:=fEq ▸ (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp bc
    exact j.inj (fi.2 _ _ _ ent1 ent2)
  have meas:=actual_clock_measurable (hb_model_zfc_l Z p) v0ω oκ ultra cc np complete fiN
  have kθ:N.mem κ0 θ0:=show M.mem κ0.val θ.val from κEq.symm ▸ T.kθ
  exact ⟨κ0,θ0,kθ,meas,B,dd,θ,rfl,hart⟩

#print axioms actual_local_hod_clock_measurable
end UltimateL.RouteCol.LCFD
