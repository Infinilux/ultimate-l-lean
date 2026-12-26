import ColumnLCFDGXLocalOD
import ColumnLCFDSubsetReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "H" => hb_model_l Z
set_option maxHeartbeats 16000000

/-- The game measure is constructed in the larger actual invariant HOD
and descends as a genuine hereditary p-OD object. Determinacy is invoked
only on p-OD payoffs; no full local AD or choice in the ambient AD model
is used. -/
theorem local_gx_hod_measure {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T0)
    {v B θ A P a b t u extra Ar J idx z o D Pack c d0 T':(H q).Domain}
    (T:FixedReflection (hb_model_zfc_l Z q) mixed_schema Pack θ B v Ar J)
    (vw:v.val=w) (dd:B.val=d) (tt:T'.val=T0)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (prod:(H q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Ar v v)
    (inj:(H q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) J Ar v)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (number:Gs_number_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v T' idx)
    (pack:LCProgramPacket (M:=H q) D v B θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=H q) extra Ar J idx z o)
    (zw:(H q).mem z v) (ow:(H q).mem o v) (ne:z≠o)
    (ct:(H q).mem c θ) (dr:(H q).mem d0 B) (dq:LCQuery (M:=H q) T.Q T.H c d0)
    (ctx:CoherentContext (hb_model_zfc_l Z q) θ B T.P T.H T.len T.κ A)
    (od:∀i:Fin 11,Ob_d p ([v,B,Ar,J,T.Q,T.H,c,T.len,T',z,o].get i).val)
    (instr:∀r,(H q).mem r B→∃s,(H q).mem s B∧∀H0 k,(H q).mem H0 T.X→(H q).mem k θ→
      (mixed_schema.denote (⟨fun i=>[H0,k,Pack].get i,fun _=>Pack⟩:Env (H q) 3) s↔
        ∀s',(H q).mem s' B→∀v',(H q).mem v' B→GhSplit (hb_model_zf_l Z q) v v' r s'→
          Formula.satisfies (⟨fun i=>[v',H0,k,D].get i,fun _=>D⟩:Env (H q) 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H0,k,Pack].get i,fun _=>Pack⟩:Env (H q) 3) s'))
    (tail:∀y,(H q).mem y B→∃r,(H q).mem r B∧∀H0 k,(H q).mem H0 T.X→(H q).mem k θ→
      (mixed_schema.denote (⟨fun i=>[H0,k,Pack].get i,fun _=>Pack⟩:Env (H q) 3) r↔
        Formula.satisfies (⟨fun i=>[y,H0,k,D].get i,fun _=>D⟩:Env (H q) 4) clock_named_formula)):
    let N:=hb_model_l Z p
    ∃v0 len0 U:N.Domain,v0.val=w∧N.IsOmega v0∧len0.val=T.len.val∧N.IsOrdinal len0∧
      Maximal_d len0 U∧FilterZF.Cc_d v0 len0 U∧
      ∀i,N.mem i len0→∃B,N.mem B U∧¬N.mem i B:=by
  intro N
  let L:=H q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let V:=hb_model_zf_l Z p
  let CN:=hb_model_zfc_l Z p
  let JN:=kp_pair_l (ZF.modelsKP V)
  let JL:=kp_pair_l (ZF.modelsKP W)
  let j:FullMap N L:=⟨fun a=>⟨a.val,vp_hb_mono Z po a.val a.property⟩,
    fun a b h=>Subtype.ext (congrArg (fun z:L.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have olenM:M.IsOrdinal T.len.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (T.oθ.mem T.lt)
  let len0:N.Domain:=⟨T.len.val,ha_ordinal_l Z false p olenM⟩
  have lenEq:j.map len0=T.len:=Subtype.ext rfl
  have olen:N.IsOrdinal len0:=(image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP V) (ZF.modelsKP W)).mpr (lenEq.symm ▸ T.oθ.mem T.lt)
  obtain ⟨v0,v0ω⟩:=ZF.exists_omega V
  have vEq:j.map v0=v:=(br.1.eq_l W.1 (image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP W) v0ω)).symm
  obtain ⟨P0,pow⟩:=ZF.exists_powerSet V len0
  have p0OD:Ob_d p (j.map P0).val:=oa_bracket_l.mp (ha_oa_l P0.property)
  have ODall:∀i:Fin 12,Ob_d p ([v,B,Ar,J,T.Q,T.H,c,T.len,T',z,o,j.map P0].get i).val:=
    Fin.cases (od 0) (Fin.cases (od 1) (Fin.cases (od 2) (Fin.cases (od 3) (Fin.cases (od 4) (Fin.cases (od 5)
    (Fin.cases (od 6) (Fin.cases (od 7) (Fin.cases (od 8) (Fin.cases (od 9) (Fin.cases (od 10)
      (Fin.cases p0OD (fun i=>i.elim0))))))))))))
  obtain ⟨UL,ur,uo⟩:=local_gx_measure_set_od Z real ord xr deg pair so do' ODall
  have uh:Hb_d p UL.val:=by
    apply ha_of_members_l Z (oa_bracket_l.mpr uo)
    intro b bu
    obtain ⟨b',bu',be⟩:=(e.full UL b).mp bu
    obtain ⟨b0,_,eq⟩:=(j.full P0 b').mp ((ur b').mp bu').1
    have eq':b0.val=b:=(congrArg Subtype.val eq).trans be
    exact eq' ▸ b0.property
  let U:N.Domain:=⟨UL.val,uh⟩
  have uEq:j.map U=UL:=Subtype.ext rfl
  have read A0:N.mem A0 U↔N.MemberSubset A0 len0∧LCGXLarge C v B Ar J T.Q T.H c T.len T' z o (j.map A0):=by
    constructor
    · intro au
      obtain ⟨ap,large⟩:=(ur (j.map A0)).mp (uEq ▸ j.mem.mpr au)
      exact ⟨(pow A0).mp (j.mem.mp ap),large⟩
    · rintro ⟨sub,large⟩
      exact j.mem.mp (uEq.symm ▸ (ur (j.map A0)).mpr ⟨j.mem.mpr ((pow A0).mpr sub),large⟩)
  have det A0:∃Pay,LCGXPayoff W v B Ar J T.Q T.H c T.len (j.map A0) Pay∧Det_d JL v B T' Pay:=
    local_gx_determinacy Z real ord xr deg pair so do' no space vw dd tt br
      (Fin.cases (od 0) (Fin.cases (od 1) (Fin.cases (od 2) (Fin.cases (od 3) (Fin.cases (od 4)
        (Fin.cases (od 5) (Fin.cases (od 6) (Fin.cases (od 7)
          (Fin.cases (oa_bracket_l.mp (ha_oa_l A0.property)) (fun i=>i.elim0))))))))))
  have decision A0 B0 (sub:N.MemberSubset A0 len0) (comp:∀i,N.mem i B0↔N.mem i len0∧¬N.mem i A0):
      N.mem A0 U∨N.mem B0 U:=by
    have subL:L.MemberSubset (j.map A0) T.len:=lenEq ▸ (image_subset_iff_l j.map j.inj j.full).mpr sub
    have compL i:L.mem i (j.map B0)↔L.mem i T.len∧¬L.mem i (j.map A0):=by
      constructor
      · intro ib
        obtain ⟨i0,ib0,rfl⟩:=(j.full B0 i).mp ib
        exact ⟨lenEq ▸ j.mem.mpr ((comp i0).mp ib0).1,fun h=>((comp i0).mp ib0).2 (j.mem.mp h)⟩
      · rintro ⟨il,na⟩
        obtain ⟨i0,il0,rfl⟩:=(j.full len0 i).mp (lenEq.symm ▸ il)
        exact j.mem.mpr ((comp i0).mpr ⟨il0,fun h=>na (j.mem.mpr h)⟩)
    obtain ⟨Pay,pay,dt⟩:=det A0
    exact (gx_determined_large C subL compL pay dt).imp (fun h=>(read A0).mpr ⟨sub,h⟩)
      (fun h=>(read B0).mpr ⟨fun i ib=>((comp i).mp ib).1,h⟩)
  have top:N.mem len0 U:=(read len0).mpr ⟨fun _ h=>h,by
    rw [lenEq]
    exact gx_reflection_large C T br prod inj ct finite dr dq (fun _ h=>h) (fun i ii _ _ _ _ _=>ii)⟩
  have cc:FilterZF.Cc_d v0 len0 U:=by
    intro F fn
    have ff:=image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) j.map j.inj j.full
      (fn0_function_l (ZF.modelsKP V) fn)
    have ff':L.IsSetFunctionFromTo JL (j.map F) v UL:=vEq ▸ uEq ▸ ff
    have fam i A (iv:L.mem i v) (ia:Rd_entry_d i A (j.map F)):LCGXLarge C v B Ar J T.Q T.H c T.len T' z o A:=
      ((ur A).mp (ff'.output_mem_of_pairMember ia)).2
    obtain ⟨i,il,all⟩:=gx_countably_intersects C T br prod inj pack arith zw ow ne ct dr dq finite number instr ff'.1
      (fun k kv=>by obtain ⟨A,_,ka⟩:=ff'.2.2 k kv;exact ⟨A,ka⟩) fam
    obtain ⟨i0,il0,eq⟩:=(j.full len0 i).mp (lenEq.symm ▸ il)
    refine ⟨i0,il0,fun n A nv na=>?_⟩
    obtain ⟨r,pr,rf⟩:=na
    have entry:Rd_entry_d (j.map n) (j.map A) (j.map F):=⟨j.map r,image_kpair_l j.map j.full pr,j.mem.mpr rf⟩
    exact j.mem.mp (eq.symm ▸ all (j.map n) (j.map A) (vEq ▸ j.mem.mpr nv) entry)
  have filt:=gx_filter_logic CN v0ω cc (fun A au=>((read A).mp au).1) top decision
  refine ⟨v0,len0,U,(congrArg Subtype.val vEq).trans vw,v0ω,rfl,olen,filt.1,cc,?_⟩
  intro i ii
  obtainₛ A0,ar:=⟪j0∈len0 | j0≠i⟫
  have arL k:L.mem k (j.map A0)↔L.mem k T.len∧k≠j.map i:=by
    constructor
    · intro ka
      obtain ⟨k0,kA,rfl⟩:=(j.full A0 k).mp ka
      obtain ⟨kl,neq⟩:=(ar k0).mp kA
      exact ⟨lenEq ▸ j.mem.mpr kl,fun h=>neq (j.inj h)⟩
    · rintro ⟨kl,neq⟩
      obtain ⟨k0,kl0,rfl⟩:=(j.full len0 k).mp (lenEq.symm ▸ kl)
      exact j.mem.mpr ((ar k0).mpr ⟨kl0,fun h=>neq (congrArg j.map h)⟩)
  have il:L.mem (j.map i) T.len:=lenEq ▸ j.mem.mpr ii
  obtain ⟨s⟩:=T.stage (j.map i) il
  obtain ⟨r,rr,rq,cut⟩:=gx_clock_tail_query C T br prod inj ctx pack ct s.aκ tail
  refine ⟨A0,(read A0).mpr ⟨fun k ka=>((ar k).mp ka).1,?_⟩,fun ia=>((ar i).mp ia).2 rfl⟩
  apply gx_reflection_large C T br prod inj ct finite rr rq (fun k ka=>((arL k).mp ka).1)
  intro k kl e' b' V' at' rv
  obtain ⟨s'⟩:=T.stage k kl
  obtain ⟨_,_,eq⟩:=stamped_at_unique C T.hf.1 at' s'.at'
  have a: L.mem s.a s'.a:=(cut k kl s').mp (eq ▸ rv)
  refine (arL k).mpr ⟨kl,fun eqk=>?_⟩
  subst k
  have preEq:s.pre=s'.pre:=W.1.eq_of_same_members _ _ fun z=>by
    constructor
    · intro zpre
      obtain ⟨j0,v0',pair⟩:=s.prev.1 z zpre
      obtain ⟨p0,pair',zp⟩:=(s'.prev.2 j0 v0').mpr ((s.prev.2 j0 v0').mp ⟨z,pair,zpre⟩)
      exact kpair_unique_l L W.1 pair' pair ▸ zp
    · intro zpre
      obtain ⟨j0,v0',pair⟩:=s'.prev.1 z zpre
      obtain ⟨p0,pair',zp⟩:=(s.prev.2 j0 v0').mpr ((s'.prev.2 j0 v0').mp ⟨z,pair,zpre⟩)
      exact kpair_unique_l L W.1 pair' pair ▸ zp
  exact KP.mem_irrefl_d (ZF.modelsKP W) s.a ((clock_compare C T.oθ s.aθ s'.aθ s.clock (preEq.symm ▸ s'.clock)).symm ▸ a)

#print axioms local_gx_hod_measure
end UltimateL.RouteCol.LCFD
