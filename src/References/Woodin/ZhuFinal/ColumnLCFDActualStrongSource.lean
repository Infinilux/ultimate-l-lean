import ColumnLCFDStrongDeck
import ColumnLCFDActualClockMeasurable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section
variable (q p:M.Domain)
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)

/-- The one actual stopped LCFD source, with all data needed by
5.20-5.32 and by the old measure proof. Every field is produced
below from the original local HOD inputs. -/
structure LocalStrongSource (S w d T0:M.Domain) where
  v : (hb_model_l Z q).Domain
  B : (hb_model_l Z q).Domain
  θ : (hb_model_l Z q).Domain
  vw : v.val=w
  dd : B.val=d
  real : Baire_d I0 v B
  hart : (hb_model_l Z q).IsHartogsNumber I0 θ B
  reg : (hb_model_l Z q).IsRegularCardinal I0 θ
  A : (hb_model_l Z q).Domain
  af : (hb_model_l Z q).IsSetFunction I0 A
  adom : (hb_model_l Z q).IsDomainOf I0 θ A
  rows : ∀e N,Rd_entry_d e N A→(∃b,(hb_model_l Z q).mem b e)→
    (hb_model_l Z q).IsSetFunctionFromTo I0 N B e∧(hb_model_l Z q).IsSetSurjectiveOnto I0 N B e
  Tfin : (hb_model_l Z q).Domain
  tt : Tfin.val=T0
  finite : Fseq_space_d I0 v v Tfin
  Ar : (hb_model_l Z q).Domain
  J : (hb_model_l Z q).Domain
  prod : (hb_model_l Z q).IsCartesianProduct I0 Ar v v
  inj : (hb_model_l Z q).IsSetInjectionFromTo I0 J Ar v
  idx : (hb_model_l Z q).Domain
  num : Gs_number_d I0 v Tfin idx
  z : (hb_model_l Z q).Domain
  o : (hb_model_l Z q).Domain
  ze : ∀b,¬(hb_model_l Z q).mem b z
  zw : (hb_model_l Z q).mem z v
  ow : (hb_model_l Z q).mem o v
  ne : z≠o
  P : (hb_model_l Z q).Domain
  a : (hb_model_l Z q).Domain
  b : (hb_model_l Z q).Domain
  t : (hb_model_l Z q).Domain
  u : (hb_model_l Z q).Domain
  resp : GhResponses (M:=L) v B P
  tags : GhTags (M:=L) B a b t u
  extra : (hb_model_l Z q).Domain
  arith : LCGXArithmetic (M:=L) extra Ar J idx z o
  D0 : (hb_model_l Z q).Domain
  packet : LCProgramPacket (M:=L) D0 v B θ A P a b t u extra
  Top : (hb_model_l Z q).Domain
  Qf : (hb_model_l Z q).Domain
  Jf : (hb_model_l Z q).Domain
  ext : (hb_model_l Z q).Domain
  D : (hb_model_l Z q).Domain
  top : VpTopDegree S d Top.val
  topSub : (hb_model_l Z q).MemberSubset Top B
  topNonempty : ∃y,(hb_model_l Z q).mem y Top
  qfProd : (hb_model_l Z q).IsCartesianProduct I0 Qf Tfin Tfin
  jfInj : (hb_model_l Z q).IsSetInjectionFromTo I0 Jf Qf v
  md : LCSelectorMeta (M:=L) ext Top Tfin Qf Jf
  pad : KPair_d L D D0 ext
  Pack : (hb_model_l Z q).Domain
  T : FixedReflection C mixed_schema Pack θ B v Ar J
  normals : ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈strong_tests→∀y,(hb_model_l Z q).mem y B→
      ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
        (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env L 3) r↔
          Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env L 4) φ)
  instrs : ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈strong_tests→∀y,(hb_model_l Z q).mem y B→
      ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
        (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env L 3) r↔
          ∀s,(hb_model_l Z q).mem s B→∀u,(hb_model_l Z q).mem u B→GhSplit W v u y s→
            Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env L 4) φ→
            mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env L 3) s)
  trueCode : (hb_model_l Z q).Domain
  trueReal : (hb_model_l Z q).mem trueCode B
  trueQuery : ∀c,(hb_model_l Z q).mem c θ→LCQuery (M:=L) T.Q T.H c trueCode
  ctx : CoherentContext C θ B T.P T.H T.len T.κ A
  Fc : (hb_model_l Z q).Domain
  Gc : (hb_model_l Z q).Domain
  Uc : (hb_model_l Z q).Domain
  sc : LCScopedCoding C v B A T.H T.κ P a b t u Fc Gc Uc
  ff : (hb_model_l Z q).IsSetFunction I0 Fc
  onto : ∀i,(hb_model_l Z q).mem i T.κ→∃r,(hb_model_l Z q).mem r B∧Rd_entry_d r i Fc
  prog : GhPrograms W v B T.κ Gc P a b t u Uc
  Clock : (hb_model_l Z q).Domain
  clockSpec : @LCClockFunction L T.H T.len T.κ Clock
  clockInj : (hb_model_l Z q).IsSetInjectionFromTo I0 Clock T.len T.κ
  vo : Ob_d p v.val
  bo : Ob_d p B.val
  θo : Ob_d p θ.val
  ao : Ob_d p A.val
  to' : Ob_d p Tfin.val
  aro : Ob_d p Ar.val
  jo : Ob_d p J.val
  io : Ob_d p idx.val
  zo : Ob_d p z.val
  oo : Ob_d p o.val
  po : Ob_d p P.val
  aO : Ob_d p a.val
  bO : Ob_d p b.val
  tO : Ob_d p t.val
  uO : Ob_d p u.val
  eo : Ob_d p extra.val
  d0O : Ob_d p D0.val
  topO : Ob_d p Top.val
  qfO : Ob_d p Qf.val
  jfO : Ob_d p Jf.val
  dO : Ob_d p D.val
  packO : Ob_d p Pack.val
  ho : Ob_d p T.H.val
  qo : Ob_d p T.Q.val
  fo : Ob_d p T.F.val
  lenO : Ob_d p T.len.val
  κO : Ob_d p T.κ.val
  fcO : Ob_d p Fc.val
  gcO : Ob_d p Gc.val
  ucO : Ob_d p Uc.val
  clockO : Ob_d p Clock.val

end

set_option maxHeartbeats 20000000 in
theorem actual_local_strong_source {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (cap:∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (space:Fseq_space_d I w w T0):Nonempty (LocalStrongSource Z q p S w d T0):=by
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
  obtain ⟨_,_,_,_,_,_,_,lim⟩:=vp_hartogs_rank_parameters C br hart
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
  obtain ⟨D0,pack⟩:=program_packet_exists C v B θ A P a b t u extra
  have d0O:=local_program_packet_od Z pack ⟨vo,bo,θo,ao,pO,aO,bO,tO,uO,eo⟩
  obtain ⟨Top,Qf,Jf,ext,D,top,topO,bs,bn,qp,ji,qfO,jfO,md,pad,dO⟩:=
    local_selector_deck_metadata Z real xr deg po so do' dd br finite to' d0O
  obtain ⟨Pack,T,packO,ho,qo,fo,normals,instrs⟩:=local_strong_deck Z real ord xr deg pair so do' br hart reg lim.2
    ⟨dO,θo,bo,vo,aro,jo⟩
  obtain ⟨h,hf,hr⟩:=ZF.exists_constantFunction W J (source:=v) zw
  have hB:H.mem h B:=(br.2 h).mpr hf
  obtain ⟨r,rr,normal⟩:=normals gx_true_formula gx_true_closed (by simp [strong_tests]) h hB
  obtain ⟨d0,dr,single⟩:=single_query W br prod inj rr
  have hx:H.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have dq c (ct:H.mem c θ):LCQuery (M:=H) T.Q T.H c d0:=
    (T.query ..).mpr ⟨hx,ct,dr,(single ..).mpr ((T.base ..).mpr ⟨hx,ct,rr,
      (normal T.H c hx ct).mpr (gx_true_read _)⟩)⟩
  have ctx:CoherentContext C θ B T.P T.H T.len T.κ A:=
    ⟨hart.1,T.kθ,hart.1.mem T.lt,T.recordSpace,T.hf,T.clock,T.first,af,adom,rows⟩
  have lenM:M.IsOrdinal T.len.val:=θM.mem T.lt
  have lenO:Ob_d p T.len.val:=ob_ordinal_l Z p lenM
  have κM:M.IsOrdinal T.κ.val:=θM.mem T.kθ
  have κO:Ob_d p T.κ.val:=ob_ordinal_l Z p κM
  obtain ⟨Fp,Gp,Up,sc,ff,onto,prog,fcO,gcO,ucO⟩:=local_scoped_coding_od Z real ord xr deg pair so do' br ctx
    ⟨vo,bo,κO,ao,ho,pO,aO,bO,tO,uO⟩
  obtain ⟨Clock,cs,ci,uniq⟩:=clock_function_exists C T
  let ψ:UnarySchema 3:=⟨closedₛ lcClockFunction_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env H 3:=⟨fun i=>[T.H,T.len,T.κ].get i,fun _=>v⟩
  have clockO:Ob_d p Clock.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
      (Fin.cases ho (Fin.cases lenO (Fin.cases κO (fun i=>i.elim0)))) Clock
    intro F'
    have read:ψ.denote ρ F'↔LCClockFunction (L:=H) T.H T.len T.κ F':=by
      simp only [ψ,ρ,schema_eval,lcClockFunction_sat_l C];rfl
    exact read.trans ⟨uniq F',fun eq=>eq.symm ▸ cs⟩
  exact ⟨⟨v,B,θ,vw,dd,br,hart,reg,A,af,adom,rows,basis.T,tt,finite,Ar,J0,prod,inj,idx,num,
    z,o,ze,zw,ow,ne,P,a,b,t,u,resp,tags,extra,arith,D0,pack,Top,Qf,Jf,ext,D,top,bs,bn,qp,ji,md,pad,
    Pack,T,normals,instrs,d0,dr,dq,ctx,Fp,Gp,Up,sc,ff,onto,prog,Clock,cs,ci,
    vo,bo,θo,ao,to',aro,jo,io,zo,oo,pO,aO,bO,tO,uO,eo,d0O,topO,qfO,jfO,dO,packO,ho,qo,fo,lenO,κO,fcO,gcO,ucO,clockO⟩⟩

#print axioms actual_local_strong_source
end UltimateL.RouteCol.LCFD
