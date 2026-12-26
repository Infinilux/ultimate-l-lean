import ColumnZhuOriginalWindowActual
import ColumnZhuUniformSourceSlots
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

/-- The same fixed accessible window after ANY actual product generic.
Every checked original ground pin is in the upper true rank, and all
variable source slots are automatically captured by their exact native
bounded construction. -/
theorem zhu_gtg_uniform_rank_values {w η U P L r m D source:M.Domain}
    (hw:M.IsOmega w)(heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)(wm:M.mem w m)
    (rank:V_d I m D)(ηD:M.mem η D)(UD:M.mem U D)(PD:M.mem P D)(LD:M.mem L D)
    (sourceD:M.mem source D)
    (v:Fin 30→(extension_l M Z P L P G).Domain)
    (read:ZhuGTGSourceInnerRead (preserves_zf_l (prod.order_l Z) Z gen) v R (e.map source)):
    ∃V:(extension_l M Z P L P G).Domain,
      V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (prod.order_l Z) Z gen))) (e.map m) V∧
      (∀x,M.mem x D→(extension_l M Z P L P G).mem (e.map x) V)∧
      ∀i,(extension_l M Z P L P G).mem (v i) V:=by
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  have wo:M.mem w D:=ZF.v_ordinal_mem_l I Z rank wm
  obtain ⟨c,T,sm,zc⟩:=zc_inaccessible_l CM hw wm reg str rank
  let B:=smdl_structure_l I (R:=T) sm.1.2.1
  let NC:=zc.native_l I Z hw
  let NZ:=ZFC.models_zf_l NC
  let inc:=zhu_rank_include CM rank sm
  let w0:B.Domain:=⟨w,wo⟩
  let h0:B.Domain:=⟨η,ηD⟩
  let U':B.Domain:=⟨U,UD⟩
  let P':B.Domain:=⟨P,PD⟩
  let L':B.Domain:=⟨L,LD⟩
  obtain ⟨w',hω⟩:=ZF.exists_omega NZ
  have ew:M.IsOmega w'.val:=image_omega_kp_l inc.map inc.inj inc.full NZ (ZF.modelsKP Z) hω
  have wEq:w'.val=w:=ew.eq_l Z.1 hw
  have we0:w'=w0:=Subtype.ext wEq
  have hw0:B.IsOmega w0:=we0 ▸ hω
  have h0f:B.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP NZ)) h0 w0 U':=
    fn0_function_l (ZF.modelsKP NZ) ((image_fn0_weak_iff_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full).mpr
      (fn0_of_function_l (ZF.modelsKP Z) heights))
  have pr:Fp_product_d NZ w0 h0 P' L':=zhu_native_fp_product_down Z NZ inc hw0 h0f prod
  have lower:Generic_d B P' L' P' (G ∘ Subtype.val):=
    gen.ground_pull_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full (B:=P') (R:=L') (z:=P')
  obtain ⟨g,gg,t,V,vr,range,vals,chk,r0,r1,R0,R1,rn0,rv0,rn1,rv1,re⟩:=
    zhu_rank_common_Rstar CM sm hw wm reg str rank NC rfl hw0 h0f pr gen
  have ge:∀a,g.map a=e.map a:=fun a=>(gg a).unique_l (prod.order_l Z) Z gen (eg a)
  have vr0:V_d (kp_pair_l (ZF.modelsKP ZE)) (e.map m) V:=ge m ▸ vr
  have R1e:R1=R:=qval_unique_l (rn1.unique_l Z rp ▸ rv1) rv
  obtain ⟨j,jg,_⟩:=zhu_actual_checked_map NZ (pr.order_l NZ) lower
  have comm (a:B.Domain):t.map (j.map a)=e.map a.val:=
    (chk a _ (jg a)).trans (ge a.val)
  have checked x (xd:M.mem x D):E.mem (e.map x) V:=(range _).mpr ⟨j.map ⟨x,xd⟩,comm ⟨x,xd⟩⟩
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨em,ec,ef,ei,_⟩:=check_map_ordinals_l (prod.order_l Z) Z gen bg
  let e1:FullMap M E:=⟨em,ei,ef⟩
  have e1g a:Gval_d M P L P G a (e1.map a):=
    (gval_check_map_l (prod.order_l Z) Z gen bg e1.map ec a (e1.map a)).mpr rfl
  have e1e:∀a,e1.map a=e.map a:=fun a=>(e1g a).unique_l (prod.order_l Z) Z gen (eg a)
  obtain ⟨μ,μm,small⟩:=ZFC.inaccessible_member_small_l CM hw wm reg str rank PD
  obtain ⟨rE,_⟩:=small_inaccessible_l CM hw wm small μm reg str (prod.order_l Z) gen bg e1.map e1.inj e1.full ec
  have lim:E.IsLimitOrdinal (e.map m):=e1e m ▸ rE.isLimitOrdinal
  let rr:ZhuRankRange ZE t (e.map m) V:=⟨vr0,lim,range⟩
  have fields:=zhu_gtg_uniform_source_slots (preserves_zf_l (pr.order_l NZ) NZ lower) ZE t rr read (checked source sourceD)
  exact ⟨V,vr0,checked,fields.2⟩

#print axioms zhu_gtg_uniform_rank_values
end UltimateL.RouteCol
