import ColumnZhuRankWindowChoose
import ColumnZhuRankCommonRstar
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 11000000
set_option maxRecDepth 8000

section ProductDown
variable {A B:Structure.{0}}(ZA:A.Models ZF)(ZB:B.Models ZF)(e:FullMap B A)
local_alias "J" => kp_pair_l (ZF.modelsKP ZB)
/-- Pull the actual whole continuation presentation back along a full
map retaining its parameters. Its literal conditions and every order
entry are fixed, even if the larger relation has other non-pair elements. -/
theorem zhu_native_fp_product_down {ω η U P Q:B.Domain}
    (hw:B.IsOmega ω) (fa:B.IsSetFunctionFromTo J η ω U)
    (pr:Fp_product_d ZA (e.map ω) (e.map η) (e.map P) (e.map Q)):
    Fp_product_d ZB ω η P Q := by
  have hw':A.IsOmega (e.map ω):=image_omega_kp_l e.map e.inj e.full ZB (ZF.modelsKP ZA) hw
  obtain ⟨P₀,Q₀,localPr⟩:=fp_product_l ZB hw fa
  have p':Fp_product_d ZA (e.map ω) (e.map η) (e.map P₀) (e.map Q₀):=
    localPr.ground_image_l ZB ZA e.map e.inj e.full hw hw' fa
  have eq:=e.inj (ZA.1.eq_of_same_members _ _ fun p=>(p'.conditions p).trans (pr.conditions p).symm)
  subst P₀
  refine ⟨localPr.conditions,fun p q=>?_⟩
  have read:Rd_entry_d p q Q↔Rd_entry_d p q Q₀:=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZB)) ZA.1 p q Q).trans
      (((pr.order (e.map p) (e.map q)).trans (p'.order (e.map p) (e.map q)).symm).trans
        (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZB)) ZA.1 p q Q₀).symm)
  exact read.trans (localPr.order p q)

end ProductDown

/-- Actual original high rank over the SAME original collapse.
All source coordinates, including the true β0, were pinned before
choosing the inaccessible. The resulting TOP packet and all old
literal continuation signs are kernel-checked, not reflection guesses. -/
theorem zhu_gtg_original_window_actual {w η U P L r o m D:M.Domain}
    (hw:M.IsOmega w)(_empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (CN:(extension_l M Z P L P G).Models ZFC)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)(wm:M.mem w m)
    (rank:V_d I m D)(ηD:M.mem η D)(UD:M.mem U D)(PD:M.mem P D)(LD:M.mem L D)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) D)(sd:∀i,M.mem (s i) D)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    {S k l n U0 B0:M.Domain}
    (rows:VpPairPacket Z (s 1) S k ∧ VpPairPacket Z k (s 3) l ∧
      VpPairPacket Z l U0 n ∧ VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S D∧M.mem k D∧M.mem l D∧M.mem n D∧M.mem U0 D∧M.mem B0 D)
    (ze:∀x,¬M.mem x (s 2))
    {V:(extension_l M Z P L P G).Domain}
    (vr:V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map m) V)
    (v:Fin 30→(extension_l M Z P L P G).Domain)(vD:∀i,(extension_l M Z P L P G).mem (v i) V)
    (read:ZhuGTGSourceInnerRead (ZFC.models_zf_l CN) v R (e.map (s 7)))
    (wv:v 0=e.map w)
    {S1 k1 l1 n1 U1 B1 α β:(extension_l M Z P L P G).Domain}
    (rows1:VpPairPacket (ZFC.models_zf_l CN) (v 18) S1 k1∧
      VpPairPacket (ZFC.models_zf_l CN) k1 (v 20) l1∧
      VpPairPacket (ZFC.models_zf_l CN) l1 U1 n1∧
      VpPairPacket (ZFC.models_zf_l CN) n1 B1 (v 8))
    (rowV:(extension_l M Z P L P G).mem S1 V∧(extension_l M Z P L P G).mem k1 V∧
      (extension_l M Z P L P G).mem l1 V∧(extension_l M Z P L P G).mem n1 V∧
      (extension_l M Z P L P G).mem U1 V∧(extension_l M Z P L P G).mem B1 V)
    (pins:EffQLowPins (v 19) (v 1) (v 2) α β)
    (aV:(extension_l M Z P L P G).mem α V)(bV:(extension_l M Z P L P G).mem β V)
    {G2:(extension_l M Z P L P G).Domain→Prop}
    (gen2:Generic_d (extension_l M Z P L P G) (v 25) (v 26) (v 25) G2)(pg2:G2 (v 14)):
    ∃dn:Nonempty {x // M.mem x D},∃DZ:(rt_model_l D dn).Models ZF,
      ∃out:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ,
      (∀i,(out.a i).val=a i)∧(∀i,(out.s i).val=s i)∧
      ∀u:(rt_model_l D dn).Domain,ZhuStableContinuationQuery DZ ⟨w,out.wo⟩ (out.s 8) u↔
        (extension_l M Z P L P G).mem (e.map u.val) (v 29):=by
  let E:=extension_l M Z P L P G
  let ZE:=ZFC.models_zf_l CN
  let JE:=kp_pair_l (ZF.modelsKP ZE)
  have wo:M.mem w D:=ZF.v_ordinal_mem_l I Z rank wm
  let dn:Nonempty {x // M.mem x D}:=⟨⟨w,wo⟩⟩
  obtain ⟨c,T,sm,zc⟩:=zc_inaccessible_l CM hw wm reg str rank
  let B:=smdl_structure_l I (R:=T) sm.1.2.1
  let NC:=zc.native_l I Z hw
  let NZ:=ZFC.models_zf_l NC
  let DZ:=ZFC.models_zf_l (zc.membership_l I Z hw sm dn)
  let inc:=zhu_rank_include CM rank sm
  let w0:B.Domain:=⟨w,wo⟩
  let h0:B.Domain:=⟨η,ηD⟩
  let U':B.Domain:=⟨U,UD⟩
  let P':B.Domain:=⟨P,PD⟩
  let L':B.Domain:=⟨L,LD⟩
  obtain ⟨w',hω⟩:=ZF.exists_omega NZ
  have ew:M.IsOmega w'.val:=image_omega_kp_l inc.map inc.inj inc.full NZ K hω
  have wEq:w'.val=w:=ew.eq_l Z.1 hw
  have we0:w'=w0:=Subtype.ext wEq
  have hw0:B.IsOmega w0:=we0 ▸ hω
  have h0f:B.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP NZ)) h0 w0 U':=
    fn0_function_l (ZF.modelsKP NZ) ((image_fn0_weak_iff_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full).mpr
      (fn0_of_function_l K heights))
  have pr:Fp_product_d NZ w0 h0 P' L':=zhu_native_fp_product_down Z NZ inc hw0 h0f prod
  have lower:Generic_d B P' L' P' (G ∘ Subtype.val):=gen.ground_pull_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full (B:=P') (R:=L') (z:=P')
  obtain ⟨g,gg,t,V',vr',range',vals,chk,r0,r1,R0,R1,rn0,rv0,rn1,rv1,re⟩:=
    zhu_rank_common_Rstar CM sm hw wm reg str rank NC rfl hw0 h0f pr gen
  have ge:∀a,g.map a=e.map a:=fun a=>(gg a).unique_l (prod.order_l Z) Z gen (eg a)
  have VV:V'=V:=ZF.v_unique_l JE ZE ((ge m) ▸ vr') vr
  have range:∀x,E.mem x V↔∃b,t.map b=x:=VV ▸ range'
  have R1e:R1=R:=qval_unique_l (rn1.unique_l Z rp ▸ rv1) rv
  have R0e:t.map R0=R:=re.trans R1e
  obtain ⟨j,jg,_⟩:=zhu_actual_checked_map NZ (pr.order_l NZ) lower
  have comm (a:B.Domain):t.map (j.map a)=e.map a.val:=
    (chk a _ (jg a)).trans (ge a.val)
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨em,ec,ef,ei,_⟩:=check_map_ordinals_l (prod.order_l Z) Z gen bg
  let e1:FullMap M E:=⟨em,ei,ef⟩
  have e1g a:Gval_d M P L P G a (e1.map a):=
    (gval_check_map_l (prod.order_l Z) Z gen bg e1.map ec a (e1.map a)).mpr rfl
  have e1e:∀a,e1.map a=e.map a:=fun a=>(e1g a).unique_l (prod.order_l Z) Z gen (eg a)
  obtain ⟨μ,μm,small⟩:=ZFC.inaccessible_member_small_l CM hw wm reg str rank PD
  have ⟨rE,sE⟩:=small_inaccessible_l CM hw wm small μm reg str (prod.order_l Z) gen bg e1.map e1.inj e1.full ec
  have rE0:E.IsRegularCardinal JE (e.map m):=e1e m ▸ rE
  have sE0:E.IsStrongLimitCardinal JE (e.map m):=e1e m ▸ sE
  let s0 (i:Fin 9):B.Domain:=⟨s i,sd i⟩
  have spp:Rt_tuple_d (fun i:Fin 7=>s0 ⟨i.val,by omega⟩) (s0 7):=zhu_gtg_tuple_reflect NZ Z inc sp
  have op:KPair_d B (s0 8) h0 (s0 0):=by
    obtain ⟨a,b,pp,_⟩:=image_kpair_pull_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full
      (show KPair_d M (inc.map (s0 8)) η (s 0) from outer)
    obtain ⟨ea,eb⟩:=kpair_injective_l M (image_kpair_l inc.map inc.full pp) outer
    have ae:a=h0:=Subtype.ext ea
    have be:b=s0 0:=Subtype.ext eb
    subst a;subst b;exact pp
  obtain ⟨o0,eo⟩:=KP.exists_empty (ZF.modelsKP NZ)
  have vW:E.mem (v 0) (e.map m):=wv.symm ▸ e.mem.mpr wm
  have rd:ZhuGTGSourceInnerRead ZE v (t.map R0) (t.map (j.map (s0 7))):=by
    rw [R0e,comm];exact read
  obtain ⟨top,sgn⟩:=zhu_gtg_rank_source_actual NZ CN hw0 eo h0f pr rn0 lower j jg rv0 op t rE0 sE0 vr range
    (fun i:Fin 7=>s0 ⟨i.val,by omega⟩) spp rfl v vD rd vW rows1 rowV pins aV bV gen2 pg2
  obtain ⟨out,oa,os⟩:=zhu_gtg_original_window_pack CM rank sm NZ dn DZ a s ad sd wo ηD we dp sp outer cl rows rowD ze top
  refine ⟨dn,DZ,out,oa,os,fun u=>?_⟩
  have pEq:(out.s 8)=(s0 8):=Subtype.ext (os 8)
  have sign:=zhu_gtg_window_sign_read CM sm NZ dn DZ ⟨w,out.wo⟩ (out.s 8) u
  have h:ZhuStableContinuationQuery NZ w0 (out.s 8) u↔E.mem (e.map u.val) (v 29):=by
    rw [pEq]
    exact (sgn u).trans (comm u ▸ Iff.rfl)
  exact sign.trans h

#print axioms zhu_gtg_original_window_actual
end UltimateL.RouteCol
