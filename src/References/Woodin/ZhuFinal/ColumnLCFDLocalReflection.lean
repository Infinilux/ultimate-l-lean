import ColumnLCFDOdRun
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The stopped reflection construction has actual local HOD_q values,
and is ordinal definable from the degree-invariant p, not from a chosen
generator x. The only choice in the stopping argument is in the
genuine local ZFC structure; the run itself is unique. -/
theorem local_fixed_reflection_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (φ:UnarySchema 3)
    {D θ B v Ar J:(hb_model_l Z q).Domain}
    (hart:(hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B)
    (reg:(hb_model_l Z q).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ)
    (lim:∀a,(hb_model_l Z q).mem a θ→∃b,(hb_model_l Z q).mem b θ∧(hb_model_l Z q).mem a b)
    (od:Ob_d p D.val∧Ob_d p θ.val∧Ob_d p B.val∧Ob_d p v.val∧Ob_d p Ar.val∧Ob_d p J.val):
    ∃T:FixedReflection (hb_model_zfc_l Z q) φ D θ B v Ar J,
      Ob_d p T.P.val∧Ob_d p T.X.val∧Ob_d p T.B.val∧Ob_d p T.Q.val∧
      Ob_d p T.F.val∧Ob_d p T.H.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨doD,θo,bo,vo,aro,jo⟩:=od
  obtain ⟨P,space,po⟩:=local_records_od Z real ord xr deg pair so do' θo bo
  obtain ⟨X,hspace,xo⟩:=local_histories_od Z real ord xr deg pair so do' hart.1 θo po
  obtain ⟨A,base,ao⟩:=local_base_table_od Z real ord xr deg pair so do' φ
    (D:=D) (θ:=θ) (B:=B) (X:=X)
    (Fin.cases doD (Fin.cases θo (Fin.cases bo (Fin.cases xo (fun i=>i.elim0)))))
  obtain ⟨Q,query,qo⟩:=local_conjunction_table_od Z real ord xr deg pair so do'
    (v:=v) (B:=B) (P:=Ar) (J:=J) (C':=A) (θ:=θ) (X:=X)
    (Fin.cases vo (Fin.cases bo (Fin.cases aro (Fin.cases jo (Fin.cases ao (Fin.cases θo (Fin.cases xo (fun i=>i.elim0))))))))
  obtain ⟨F,rec,fo⟩:=local_stamped_run_od Z real ord xr deg pair so do' reg lim space
    (Q:=Q) (Fin.cases qo (Fin.cases bo (Fin.cases θo (Fin.cases po (fun i=>i.elim0)))))
  have sp t:N.mem t P↔∃e c U,N.mem e θ∧N.mem c θ∧N.MemberSubset U B∧LCRecord (M:=N) t e c U:=
    (space t).trans ⟨fun ⟨e,et,c,ct,U,us,r⟩=>⟨e,c,U,et,ct,us,r⟩,fun ⟨e,c,U,et,ct,us,r⟩=>⟨e,et,c,ct,U,us,r⟩⟩
  obtain ⟨len,κ,H,lt,kθ,hr,clock,stage,first,reflect⟩:=stamped_reflection C hart rec sp
  have lo:Ob_d p len.val:=by
    let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
      fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
    exact ob_ordinal_l Z p ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (hart.1.mem lt))
  have ho:=local_history_restriction_od Z real ord xr deg pair so do' fo lo hr
  have hs H:N.mem H X↔∃i,N.mem i θ∧N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) H i P:=
    (hspace H).trans (exists_congr fun _=>and_congr Iff.rfl
      ⟨fn0_function_l (ZF.modelsKP W),fn0_of_function_l (ZF.modelsKP W)⟩)
  exact ⟨⟨P,X,A,Q,F,len,κ,H,hart.1,lt,kθ,sp,hs,base_query_read W φ base,
    conj_query_read W query,rec,hr,restrict_fn C hart.1 lt rec.1.2 hr,clock,stage,first,reflect⟩,
    po,xo,ao,qo,fo,ho⟩

#print axioms local_fixed_reflection_od
end UltimateL.RouteCol.LCFD
