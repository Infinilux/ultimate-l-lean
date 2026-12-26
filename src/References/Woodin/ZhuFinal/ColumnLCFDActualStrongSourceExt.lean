import ColumnLCFDClaimAB
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def lift_strong_test (t:Lr_formula):Lr_formula:=by
  obtain ⟨n,φ,cl⟩:=t
  by_cases hn:n=4
  · subst n
    exact ⟨4,parameter_deck_formula φ cl,parameter_deck_closed φ cl⟩
  · exact ⟨n,φ,cl⟩

theorem lift_strong_test_four (φ:Formula 1 4) (cl:φ.FreeClosed):
    lift_strong_test ⟨4,φ,cl⟩=⟨4,parameter_deck_formula φ cl,parameter_deck_closed φ cl⟩:=by
  simp [lift_strong_test]

section
variable (q p:M.Domain)
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q

/-- The same base source interface, with an extra fixed high predicate
and the actual additional tests, all read by the ONE new stopped run.
The old stopped history is not used by any proof on this source. -/
structure LocalStrongSourceExt (S w d T0:M.Domain) (extraTests:List Lr_formula) where
  base : LocalStrongSource Z q p S w d T0
  target : (hb_model_l Z q).Domain
  Dhat : (hb_model_l Z q).Domain
  pad : KPair_d L Dhat base.D target
  targetO : Ob_d p target.val
  dhatO : Ob_d p Dhat.val
  extraNormals :
    ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈extraTests→∀y,(hb_model_l Z q).mem y base.B→
      ∃r,(hb_model_l Z q).mem r base.B∧∀H c,(hb_model_l Z q).mem H base.T.X→(hb_model_l Z q).mem c base.θ→
        (mixed_schema.denote (⟨fun i=>[H,c,base.Pack].get i,fun _=>base.Pack⟩:Env L 3) r↔
          Formula.satisfies (⟨fun i=>[y,H,c,Dhat].get i,fun _=>Dhat⟩:Env L 4) φ)
  extraInstrs :
    ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈extraTests→∀y,(hb_model_l Z q).mem y base.B→
      ∃r,(hb_model_l Z q).mem r base.B∧∀H c,(hb_model_l Z q).mem H base.T.X→(hb_model_l Z q).mem c base.θ→
        (mixed_schema.denote (⟨fun i=>[H,c,base.Pack].get i,fun _=>base.Pack⟩:Env L 3) r↔
          ∀s,(hb_model_l Z q).mem s base.B→∀u,(hb_model_l Z q).mem u base.B→GhSplit W base.v u y s→
            Formula.satisfies (⟨fun i=>[u,H,c,Dhat].get i,fun _=>Dhat⟩:Env L 4) φ→
            mixed_schema.denote (⟨fun i=>[H,c,base.Pack].get i,fun _=>base.Pack⟩:Env L 3) s)

end

set_option maxHeartbeats 20000000 in
theorem actual_local_strong_source_ext {q p S w d T0 R x:M.Domain}
    (src:LocalStrongSource Z q p S w d T0)
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (target:(hb_model_l Z q).Domain) (targetO:Ob_d p target.val)
    (extraTests:List Lr_formula):
    ∃E:LocalStrongSourceExt Z q p S w d T0 extraTests,E.target=target∧E.base.D=src.D∧
      E.base.θ=src.θ∧E.base.B=src.B∧E.base.v=src.v:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨Dhat,pad⟩:=J.total src.D target
  have dhatO:=ob_pair_l Z p src.dO targetO (image_kpair_l e.map e.full pad)
  obtain ⟨_,_,_,_,_,_,_,lim⟩:=vp_hartogs_rank_parameters C src.real src.hart
  let tests:=strong_tests.map lift_strong_test ++ extraTests
  obtain ⟨Pack,T,packO,ho,qo,fo,norms,instr⟩:=local_mixed_reflection_od Z real ord xr deg pair so do' tests
    src.real src.hart src.reg lim.2 ⟨dhatO,src.θo,src.bo,src.vo,src.aro,src.jo⟩
  have oldMem (φ:Formula 1 4) (cl:φ.FreeClosed) (h:(⟨4,φ,cl⟩:Lr_formula)∈strong_tests):
      (⟨4,parameter_deck_formula φ cl,parameter_deck_closed φ cl⟩:Lr_formula)∈tests:=by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨4,φ,cl⟩,h,lift_strong_test_four φ cl⟩
  have newMem (φ:Formula 1 4) (cl:φ.FreeClosed) (h:(⟨4,φ,cl⟩:Lr_formula)∈extraTests):
      (⟨4,φ,cl⟩:Lr_formula)∈tests:=List.mem_append_right _ h
  let normals := fun φ cl hs=>strong_deck_normal_old W pad φ cl (norms _ _ (oldMem φ cl hs))
  let instrs := fun φ cl hs=>strong_deck_instruction_old W pad φ cl (instr _ _ (oldMem φ cl hs))
  obtain ⟨h,hf,hr⟩:=ZF.exists_constantFunction W J (source:=src.v) src.zw
  have hB:L.mem h src.B:=(src.real.2 h).mpr hf
  obtain ⟨r,rr,normal⟩:=normals gx_true_formula gx_true_closed (by simp [strong_tests]) h hB
  obtain ⟨d0,dr,single⟩:=single_query W src.real src.prod src.inj rr
  have hx:L.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have dq c (ct:L.mem c src.θ):LCQuery (M:=L) T.Q T.H c d0:=
    (T.query ..).mpr ⟨hx,ct,dr,(single ..).mpr ((T.base ..).mpr ⟨hx,ct,rr,
      (normal T.H c hx ct).mpr (gx_true_read _)⟩)⟩
  have ctx:CoherentContext C src.θ src.B T.P T.H T.len T.κ src.A:=
    ⟨src.hart.1,T.kθ,src.hart.1.mem T.lt,T.recordSpace,T.hf,T.clock,T.first,src.af,src.adom,src.rows⟩
  have lenO:=strong_source_ordinal_od Z (q:=q) (p':=p) (src.hart.1.mem T.lt)
  have κO:=strong_source_ordinal_od Z (q:=q) (p':=p) (src.hart.1.mem T.kθ)
  obtain ⟨Fp,Gp,Up,sc,ff,onto,prog,fcO,gcO,ucO⟩:=local_scoped_coding_od Z real ord xr deg pair so do' src.real ctx
    ⟨src.vo,src.bo,κO,src.ao,ho,src.po,src.aO,src.bO,src.tO,src.uO⟩
  obtain ⟨Clock,cs,ci,uniq⟩:=clock_function_exists C T
  let ψ:UnarySchema 3:=⟨closedₛ lcClockFunction_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env L 3:=⟨fun i=>[T.H,T.len,T.κ].get i,fun _=>src.v⟩
  have clockO:Ob_d p Clock.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
      (Fin.cases ho (Fin.cases lenO (Fin.cases κO (fun i=>i.elim0)))) Clock
    intro F'
    have read:ψ.denote ρ F'↔LCClockFunction (L:=L) T.H T.len T.κ F':=by
      simp only [ψ,ρ,schema_eval,lcClockFunction_sat_l C];rfl
    exact read.trans ⟨uniq F',fun eq=>eq.symm ▸ cs⟩
  let base:LocalStrongSource Z q p S w d T0:={src with
    Pack:=Pack, T:=T, normals:=normals, instrs:=instrs, trueCode:=d0,trueReal:=dr,trueQuery:=dq,ctx:=ctx,
    Fc:=Fp,Gc:=Gp,Uc:=Up,sc:=sc,ff:=ff,onto:=onto,prog:=prog,Clock:=Clock,clockSpec:=cs,clockInj:=ci,
    packO:=packO,ho:=ho,qo:=qo,fo:=fo,lenO:=lenO,κO:=κO,fcO:=fcO,gcO:=gcO,ucO:=ucO,clockO:=clockO}
  refine ⟨⟨base,target,Dhat,pad,targetO,dhatO,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro φ cl mem
    exact norms φ cl (newMem φ cl mem)
  · intro φ cl mem
    exact instr φ cl (newMem φ cl mem)

#print axioms lift_strong_test_four
#print axioms actual_local_strong_source_ext
end UltimateL.RouteCol.LCFD
