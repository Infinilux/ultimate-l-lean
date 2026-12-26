import ColumnZhuRankStableDeckImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 8500000
set_option maxRecDepth 5000

noncomputable def zhu_rank_include {m D c R:M.Domain}(rank:V_d I m D)(s:Smem_d I c D R):
    FullMap (smdl_structure_l I (R:=R) s.1.2.1) M:=
  ⟨Subtype.val,fun _ _ h=>Subtype.ext h,smem_full_l I s (v_transitive_l I rank)⟩

/-- Native rank-extension theorem instantiated on the fixed analytic
name. This creates one complete actual rank generic case, with
literal shared checked values and the actual name value. -/
theorem zhu_actual_rank_generic_with_bad {w m D c R:M.Domain}(hw:M.IsOmega w)(wm:M.mem w m)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(s:Smem_d I c D R)
    (NC:(smdl_structure_l I (R:=R) s.1.2.1).Models ZFC)
    (d:ZhuGTGGroundDeck (smdl_structure_l I (R:=R) s.1.2.1) (ZFC.models_zf_l NC))
    {G:M.Domain→Prop}(gen:Generic_d M d.P.val d.L.val d.P.val G)
    (pg:G d.p.val)
    (nameReal:∀u:(extension_l M Z d.P.val d.L.val d.P.val G).Domain,
      ∀e:FullMap M (extension_l M Z d.P.val d.L.val d.P.val G),
      (∀x,Gval_d M d.P.val d.L.val d.P.val G x (e.map x))→
      Qval_d M d.P.val d.L.val d.P.val G d.τ.val u→
      Fn0_d (e.map d.w.val) (e.map d.w.val) u):
    ∃v:ZhuRankJointGeneric (ZFC.models_zf_l NC) Z d.stable
      (d.stable.image (ZFC.models_zf_l NC) Z (zhu_rank_include CM rank s)) (zhu_rank_include CM rank s),
      v.G'=G∧v.G=(fun q=>G q.val)∧
      Nonempty (ZhuBadRankPack (preserves_zf_l d.ord (ZFC.models_zf_l NC) v.src.gen)
        v.src.cert.w v.src.cert.lam v.src.cert.P v.src.cert.Q v.src.cert.C v.src.cert.NP
        v.src.cert.one v.src.cert.one v.src.cert.F v.src.cert.T):=by
  let N:=smdl_structure_l I (R:=R) s.1.2.1
  let ZN:=ZFC.models_zf_l NC
  let j:=zhu_rank_include CM rank s
  let D' := d.stable.image ZN Z j
  let O:=D'.order
  let E:=extension_l M Z d.P.val d.L.val d.P.val G
  let ZE:=preserves_zf_l O Z gen
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨em,ec,ef,ei,_⟩:=check_map_ordinals_l O Z gen bg
  let e:FullMap M E:=⟨em,ei,ef⟩
  have eg (a:M.Domain):Gval_d M d.P.val d.L.val d.P.val G a (e.map a):=
    (gval_check_map_l O Z gen bg e.map ec a (e.map a)).mpr rfl
  have low:Generic_d N d.P d.L d.P (fun q=>G q.val):=vp_generic_reflect Z ZN j (P0:=d.P) (L0:=d.L)
    rfl (fun a b _ _=>image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZN)) Z.1 a b d.L) gen
  let L:=extension_l N ZN d.P d.L d.P (fun q=>G q.val)
  let ZL:=preserves_zf_l d.ord ZN low
  obtain ⟨V,S,vr,tm,ti,tr,tf,vals,_,_⟩:=rank_extension_l CM s hw wm reg str rank ZN d.ord gen bg e.map e.inj e.full ec
  let t:FullMap L E:=⟨tm,ti,tf⟩
  obtain ⟨μ,μm,sz⟩:=ZFC.inaccessible_member_small_l CM hw wm reg str rank d.P.property
  obtain ⟨rE,_⟩:=small_inaccessible_l CM hw wm sz μm reg str O gen bg e.map e.inj e.full ec
  obtain ⟨el,elg,_⟩:=zhu_actual_checked_map ZN d.ord low
  have eq (a:N.Domain):t.map (el.map a)=e.map a.val:=by
    obtain ⟨p,τ,pg,ck,value⟩:=elg a
    have ch:Check_d M p.val a.val τ.val:=image_check_l j.map j.inj j.full (ZF.modelsKP ZN) Z.1 ck
    exact (show Gval_d M d.P.val d.L.val d.P.val G a.val (t.map (el.map a)) from
      ⟨p.val,τ.val,pg,ch,vals τ _ value⟩).unique_l O Z gen (eg a.val)
  obtain ⟨y,yv⟩:=name_value_l (R:=d.L) (z:=d.P) (U:=fun q=>G q.val) d.nt
  have uv:Qval_d M d.P.val d.L.val d.P.val G d.τ.val (t.map y):=vals d.τ y yv
  have yr:=nameReal _ e eg uv
  have yr':Fn0_d (t.map (el.map d.w)) (t.map (el.map d.w)) (t.map y):=by rw [eq];exact yr
  have rl: L.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZL)) y (el.map d.w) (el.map d.w):=
    fn0_function_l (ZF.modelsKP ZL) ((rq_fn_image_l ZL ZE t.map t.inj t.full ..).mpr yr')
  let lo:=d.genericDeck ZN low el elg y yv rl
  let v:ZhuRankJointGeneric ZN Z d.stable D' j:=
    ⟨_,G,lo,gen,e,eg,t,e.map m,V,⟨vr,rE.isLimitOrdinal,tr⟩,eq,t.map y,uv,rfl,rfl,pg,pg⟩
  have bad:=zhu_bad_rank_pack_image ZN ZL el d.cert.hw d.cert.badEq
  exact ⟨v,rfl,rfl,⟨bad⟩⟩
theorem zhu_actual_rank_generic {w m D c R:M.Domain}(hw:M.IsOmega w)(wm:M.mem w m)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(s:Smem_d I c D R)
    (NC:(smdl_structure_l I (R:=R) s.1.2.1).Models ZFC)
    (d:ZhuGTGGroundDeck (smdl_structure_l I (R:=R) s.1.2.1) (ZFC.models_zf_l NC))
    {G:M.Domain→Prop}(gen:Generic_d M d.P.val d.L.val d.P.val G)
    (pg:G d.p.val)
    (nameReal:∀u:(extension_l M Z d.P.val d.L.val d.P.val G).Domain,
      ∀e:FullMap M (extension_l M Z d.P.val d.L.val d.P.val G),
      (∀x,Gval_d M d.P.val d.L.val d.P.val G x (e.map x))→
      Qval_d M d.P.val d.L.val d.P.val G d.τ.val u→
      Fn0_d (e.map d.w.val) (e.map d.w.val) u):
    ∃v:ZhuRankJointGeneric (ZFC.models_zf_l NC) Z d.stable
      (d.stable.image (ZFC.models_zf_l NC) Z (zhu_rank_include CM rank s)) (zhu_rank_include CM rank s),
      v.G'=G∧v.G=(fun q=>G q.val):=by
  obtain ⟨v,e1,e2,_⟩:=zhu_actual_rank_generic_with_bad CM hw wm reg str rank s NC d gen pg nameReal
  exact ⟨v,e1,e2⟩

#print axioms zhu_actual_rank_generic_with_bad
#print axioms zhu_actual_rank_generic
end UltimateL.RouteCol
