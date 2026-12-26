import ColumnLCFDAtomReflection
import ColumnLCFDLocalReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCMemModel / lcMemModel_m (Y c) in M using I,Z.1 :=
  ⟪∃R,smem_sat_l(c,Y,R)⟫
set_predicate LCNumberTable / lcNumberTable_m (w N) in M using I,Z.1 :=
  ⟪LCRelShape(N)∧∀a z,rd_entry0_sat_l(a,z,N)↔sc_num_sat_l(w,a,z)⟫

theorem local_atom_frame_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (tests:List Lr_formula)
    {v B Hist θ D L:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (vo:Ob_d p v.val)
    (rL:(hb_model_l Z q).mem B L) (hL:(hb_model_l Z q).mem Hist L)
    (θL:(hb_model_l Z q).mem θ L) (dL:(hb_model_l Z q).mem D L):
    ∃f:AtomFrame (hb_model_zf_l Z q) v B Hist θ D,
      (∀φ,φ∈tests→Lr_reflect_d (M:=hb_model_l Z q) φ.2.1 f.Y)∧
      Ob_d p f.Y.val∧Ob_d p f.model.val∧Ob_d p f.C.val∧Ob_d p f.N.val∧
      Ob_d p f.z.val∧Ob_d p f.o.val∧Ob_d p f.t.val∧Ob_d p f.u.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have odo (a:N.Domain) (oa:N.IsOrdinal a):Ob_d p a.val:=
    ob_ordinal_l Z p ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp oa)
  obtain ⟨α,Y,vr,_,ly,ref⟩:=ZF.lr_finite_l J W tests L
  have tr:=v_transitive_l J vr
  have sub:=tr L ly
  have αo:=odo α (v_ordinal_l J vr)
  let ψ:UnarySchema 1:=⟨closedₛ v_m (𝒞:=kpair_convention_l) (.bound 1) .newest⟩
  let ρ:Env N 1:=⟨fun _=>α,fun _=>α⟩
  have Yo:Ob_d p Y.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ (fun _=>αo) Y
    intro Y'
    have sat:ψ.denote ρ Y'↔V_d J α Y':=by
      simp only [ψ,ρ,schema_eval,v_sat_l J W.1];rfl
    exact sat.trans ⟨fun h=>ZF.v_unique_l J W h vr,fun eq=>eq.symm ▸ vr⟩
  obtain ⟨model,rel,sm,read⟩:=smdl_membership_l J W (show ∃x,N.mem x Y from ⟨L,ly⟩)
  let χ:UnarySchema 1:=⟨closedₛ lcMemModel_m (.bound 1) .newest⟩
  let ρM:Env N 1:=⟨fun _=>Y,fun _=>Y⟩
  have mo:Ob_d p model.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' χ ρM (fun _=>Yo) model
    intro m
    have sat:χ.denote ρM m↔∃s,Smem_d J m Y s:=by
      simp only [χ,ρM,schema_eval,lcMemModel_sat_l W];rfl
    exact sat.trans ⟨fun ⟨s,h⟩=>(smem_unique_l J W.1 h ⟨sm,read⟩).1,
      fun eq=>eq.symm ▸ ⟨rel,sm,read⟩⟩
  obtain ⟨C,N0,F,D0,codes,numsub,bij,_,fr,_,_⟩:=sc_num_tables_l J W br.1
  have num:N.IsSetInjectionFromTo J F C v:=⟨bij.1.1.mono_target_l J numsub,bij.1.2⟩
  let χC:UnarySchema 1:=⟨closedₛ scode_m (𝒞:=kpair_convention_l) (.bound 1) .newest⟩
  let ρC:Env N 1:=⟨fun _=>v,fun _=>v⟩
  have co:Ob_d p C.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' χC ρC (fun _=>vo) C
    intro C'
    have sat:χC.denote ρC C'↔Scode_d J v C':=by
      simp only [χC,ρC,schema_eval,scode_sat_l J W.1];rfl
    exact sat.trans ⟨fun h=>scode_unique_l J W.1 h codes,fun eq=>eq.symm ▸ codes⟩
  let χN:UnarySchema 1:=⟨closedₛ lcNumberTable_m (.bound 1) .newest⟩
  have fo:Ob_d p F.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' χN ρC (fun _=>vo) F
    intro F'
    have sat:χN.denote ρC F'↔LCNumberTable W v F':=by
      simp only [χN,ρC,schema_eval,lcNumberTable_sat_l W];rfl
    have spec:LCNumberTable W v F:=⟨bij.1.1.1.1,fr⟩
    exact sat.trans ⟨fun h=>vp_graph_eq_of_read W h.1 spec.1 (fun a z=>(h.2 a z).trans (fr a z).symm),
      fun eq=>eq.symm ▸ spec⟩
  obtain ⟨z,nz⟩:=num_exists_l (ZF.modelsKP W) 0
  obtain ⟨o,no⟩:=num_exists_l (ZF.modelsKP W) 1
  obtain ⟨t,nt⟩:=num_exists_l (ZF.modelsKP W) 2
  obtain ⟨u,nu⟩:=num_exists_l (ZF.modelsKP W) 3
  have odnum {k} {a:N.Domain} (h:Num_d k a):Ob_d p a.val:=odo a ((br.1.isOrdinal (ZF.modelsKP W)).mem (num_mem_l W.1 br.1 h))
  exact ⟨⟨Y,α,model,rel,C,F,z,o,t,u,br,tr,sub B rL,sub Hist hL,sub θ θL,sub D dL,sm,read,codes,num,nz,no,nt,nu⟩,
    ref,Yo,mo,co,fo,odnum nz,odnum no,odnum nt,odnum nu⟩

#print axioms local_atom_frame_od
end UltimateL.RouteCol.LCFD
