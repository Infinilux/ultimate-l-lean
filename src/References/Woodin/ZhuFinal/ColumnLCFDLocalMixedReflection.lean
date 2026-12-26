import ColumnLCFDMixedFrame
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_mixed_reflection_od {S w R x d q p:M.Domain}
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
    ∃(Pack:(hb_model_l Z q).Domain) (T:FixedReflection (hb_model_zfc_l Z q) mixed_schema Pack θ B v Ar J),
      Ob_d p Pack.val∧Ob_d p T.H.val∧Ob_d p T.Q.val∧Ob_d p T.F.val∧
      (∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈tests→∀y,(hb_model_l Z q).mem y B→
        ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
          (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) r↔
            Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env (hb_model_l Z q) 4) φ))∧
      (∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈tests→∀y,(hb_model_l Z q).mem y B→
        ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
          (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) r↔
            ∀s,(hb_model_l Z q).mem s B→∀u,(hb_model_l Z q).mem u B→GhSplit (hb_model_zf_l Z q) v u y s→
              Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env (hb_model_l Z q) 4) φ→
              mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) s)):=by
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
  obtain ⟨T,_,_,_,qO,fO,hO⟩:=local_fixed_reflection_od Z real ord xr deg pair so do' mixed_schema
    (D:=Pack) (θ:=θ) (B:=B) (v:=v) (Ar:=Ar) (J:=J) hart reg lim ⟨po',θo,bo,vo,aro,jo⟩
  have pe:P0=T.P:=W.1.eq_of_same_members _ _ fun t=>(space t).trans
    ((T.recordSpace t).trans ⟨fun ⟨e,c,U,et,ct,us,r⟩=>⟨e,et,c,ct,U,us,r⟩,
      fun ⟨e,et,c,ct,U,us,r⟩=>⟨e,c,U,et,ct,us,r⟩⟩).symm
  have xe:Hist=T.X:=W.1.eq_of_same_members _ _ fun H=>(hs H).trans
    (exists_congr fun _=>and_congr Iff.rfl ⟨fn0_function_l (ZF.modelsKP W),fn0_of_function_l (ZF.modelsKP W)⟩)
      |>.trans (pe.symm ▸ (T.hspace H).symm)
  refine ⟨Pack,T,po',hO,qO,fO,?_,?_⟩
  · intro φ cl ptest y yr
    obtain ⟨r,rr,read⟩:=mixed_frame_normal W f pack yr φ cl (ref ⟨4,φ,cl⟩ ptest)
    exact ⟨r,rr,fun H c hh ct=>read H c (xe.symm ▸ hh) ct⟩
  · intro φ cl ptest y yr
    obtain ⟨r,rr,read⟩:=mixed_frame_instruction W f pack yr φ cl (ref ⟨4,φ,cl⟩ ptest)
    exact ⟨r,rr,fun H c hh ct=>read H c (xe.symm ▸ hh) ct⟩

#print axioms local_mixed_reflection_od
end UltimateL.RouteCol.LCFD
