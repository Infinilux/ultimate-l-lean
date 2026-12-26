import ColumnLCFDAtomFrameOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_atom_packet_od {q p:M.Domain}
    {P w R X model C N z o t u D:(hb_model_l Z q).Domain}
    (pack:LCAtomPacket (M:=hb_model_l Z q) P w R X model C N z o t u D)
    (od:Ob_d p w.val∧Ob_d p R.val∧Ob_d p X.val∧Ob_d p model.val∧Ob_d p C.val∧Ob_d p N.val∧
      Ob_d p z.val∧Ob_d p o.val∧Ob_d p t.val∧Ob_d p u.val∧Ob_d p D.val):Ob_d p P.val:=by
  let H:=hb_model_l Z q
  let e:FullMap H M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨wo,ro,xo,mo,co,no,zo,oo,to,uo,do'⟩:=od
  obtain ⟨a,b,c,d,f,g,h,i,j,pa,ab,bc,cd,df,fg,gh,hi,ij,ju⟩:=pack
  have jo:=ob_pair_l Z p uo do' (image_kpair_l e.map e.full ju)
  have io:=ob_pair_l Z p to jo (image_kpair_l e.map e.full ij)
  have ho:=ob_pair_l Z p oo io (image_kpair_l e.map e.full hi)
  have go:=ob_pair_l Z p zo ho (image_kpair_l e.map e.full gh)
  have fo:=ob_pair_l Z p no go (image_kpair_l e.map e.full fg)
  have dO:=ob_pair_l Z p co fo (image_kpair_l e.map e.full df)
  have cO:=ob_pair_l Z p mo dO (image_kpair_l e.map e.full cd)
  have bO:=ob_pair_l Z p xo cO (image_kpair_l e.map e.full bc)
  have aO:=ob_pair_l Z p ro bO (image_kpair_l e.map e.full ab)
  exact ob_pair_l Z p wo aO (image_kpair_l e.map e.full pa)

theorem local_atom_reflection_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (tests:List Lr_formula)
    {D θ B v Ar J:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (hart:(hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B)
    (reg:(hb_model_l Z q).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ)
    (lim:∀a,(hb_model_l Z q).mem a θ→∃b,(hb_model_l Z q).mem b θ∧(hb_model_l Z q).mem a b)
    (od:Ob_d p D.val∧Ob_d p θ.val∧Ob_d p B.val∧Ob_d p v.val∧Ob_d p Ar.val∧Ob_d p J.val):
    ∃(Pack:(hb_model_l Z q).Domain) (T:FixedReflection (hb_model_zfc_l Z q) packed_atom_schema Pack θ B v Ar J),
      Ob_d p Pack.val∧Ob_d p T.H.val∧Ob_d p T.Q.val∧Ob_d p T.F.val∧
      ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈tests→∀y,(hb_model_l Z q).mem y B→
        ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
          (packed_atom_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) r↔
            Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env (hb_model_l Z q) 4) φ):=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨doD,θo,bo,vo,aro,jo⟩:=od
  obtain ⟨P0,space,po⟩:=local_records_od Z real ord xr deg pair so do' θo bo
  obtain ⟨Hist,hs,_⟩:=local_histories_od Z real ord xr deg pair so do' hart.1 θo po
  obtain ⟨a,ar⟩:=KP.exists_pair (ZF.modelsKP W) B Hist
  obtain ⟨b,br'⟩:=KP.exists_pair (ZF.modelsKP W) θ D
  obtain ⟨L,lr⟩:=KP.exists_unionOfTwo (ZF.modelsKP W) a b
  have rL:N.mem B L:=(lr B).mpr (.inl ((ar B).mpr (.inl rfl)))
  have hL:N.mem Hist L:=(lr Hist).mpr (.inl ((ar Hist).mpr (.inr rfl)))
  have θL:N.mem θ L:=(lr θ).mpr (.inr ((br' θ).mpr (.inl rfl)))
  have dL:N.mem D L:=(lr D).mpr (.inr ((br' D).mpr (.inr rfl)))
  obtain ⟨f,ref,yo,mo,co,fo,zo,oo,to,uo⟩:=local_atom_frame_od Z real ord xr deg pair so do' tests br vo rL hL θL dL
  obtain ⟨Pack,pack⟩:=atom_packet_exists W v B f.Y f.model f.C f.N f.z f.o f.t f.u D
  have po':Ob_d p Pack.val:=local_atom_packet_od Z pack ⟨vo,bo,yo,mo,co,fo,zo,oo,to,uo,doD⟩
  obtain ⟨T,_,_,_,qO,fO,hO⟩:=local_fixed_reflection_od Z real ord xr deg pair so do' packed_atom_schema
    (D:=Pack) (θ:=θ) (B:=B) (v:=v) (Ar:=Ar) (J:=J) hart reg lim ⟨po',θo,bo,vo,aro,jo⟩
  have pe:P0=T.P:=W.1.eq_of_same_members _ _ fun t=>(space t).trans
    ((T.recordSpace t).trans ⟨fun ⟨e,c,U,et,ct,us,r⟩=>⟨e,et,c,ct,U,us,r⟩,
      fun ⟨e,et,c,ct,U,us,r⟩=>⟨e,c,U,et,ct,us,r⟩⟩).symm
  have xe:Hist=T.X:=W.1.eq_of_same_members _ _ fun H=>(hs H).trans
    (exists_congr fun _=>and_congr Iff.rfl ⟨fn0_function_l (ZF.modelsKP W),fn0_of_function_l (ZF.modelsKP W)⟩)
      |>.trans (pe.symm ▸ (T.hspace H).symm)
  refine ⟨Pack,T,po',hO,qO,fO,?_⟩
  intro φ cl ptest y yr
  obtain ⟨r,rr,read⟩:=atom_frame_fixed_query W f yr φ cl (ref ⟨4,φ,cl⟩ ptest)
  exact ⟨r,rr,fun H c hh ct=>(packed_atom_read W pack H c r).trans (read H c (xe.symm ▸ hh) ct)⟩

#print axioms local_atom_reflection_od
end UltimateL.RouteCol.LCFD
