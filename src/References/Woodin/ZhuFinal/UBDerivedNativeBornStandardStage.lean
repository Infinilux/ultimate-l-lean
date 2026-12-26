import UBDerivedTailSameStandardCompare
import UBDerivedBornStandardResidual
import ColumnZhuEveryBornPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 12000000
include CM in
/-- Exact native prefix and literal standard bounded stage of the
SAME full collapse generic, isomorphic over every checked old object. -/
theorem zhu_native_born_standard_stage
    {w lam η U P R T U0 Q S B LB K Pstd Lstd L1 F1 F2 F3 F0:M.Domain}
    (hw:M.IsOmega w)(af:M.IsSetFunctionFromTo I η w U)
    (big:∀i κ,Rd_entry_d i κ η→M.IsUncountableCardinal I w κ)
    (inc:∀i n κ δ,M.mem i n→Rd_entry_d i κ η→Rd_entry_d n δ η→M.mem κ δ)
    (prod:Fp_product_d Z w η P R)
    (comp:VpStandardComparison CM w η P R lam T U0 Q S B LB K Pstd L1 F1 F2 F3 F0)
    (high:Levy Z w lam K Pstd Lstd)
    {G H:M.Domain→Prop}(gen:Generic_d M P R P G)(hg:Generic_d M Pstd Lstd Pstd H)
    (read:∀q,H q↔Push_generic_d Pstd L1 F0 G q)
    (u:FullMap M (extension_l M Z Pstd Lstd Pstd H))
    (ug:∀a,Gval_d M Pstd Lstd Pstd H a (u.map a))
    {y:(extension_l M Z Pstd Lstd Pstd H).Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y):
    ∃s:OrdinaryHCStage (w:=w) (δ:=lam) CM u, M.SuccessorOf s.α p.κ∧
      Miso_over_d (extension_l M Z p.C p.S p.C (fun q=>M.mem q p.C∧G q))
        s.model (Gval_d M p.C p.S p.C (fun q=>M.mem q p.C∧G q))
        (Gval_d M s.P₀ s.R₀ s.P₀ (fun q=>M.mem q s.P₀∧H q)):=by
  obtain ⟨δ,succ,δl,od,idx⟩:=vp_stage_succ CM hw af big inc comp p.iw p.succ p.last
  obtain ⟨K0,D,T0,small⟩:=levy_exists Z w δ
  have sub:=comp.ordinal.transitive.memberSubset δl
  obtain ⟨F,map,spec⟩:=vp_standard_stage_map CM hw p.nw af prod comp idx od sub p.stage.stage small
  have gread:Fp_project_d I p.C G=(fun q=>M.mem q p.C∧G q):=funext fun q=>propext
    ⟨fun ⟨qC,s,sg,sq⟩=>by
       have qP: M.mem q P:=((p.stage.stage.product_read_l Z prod p.nw).1 q |>.mp qC).1
       exact ⟨qC,gen.upward s q sg qP ((prod.order s q).mpr ⟨(gen.proper s sg).1,qP,sq⟩)⟩,
      fun ⟨qC,qg⟩=>⟨qC,q,qg,Fp_le_d.refl_l I q⟩⟩
  have same:Push_generic_d D T0 F (fun q=>M.mem q p.C∧G q)=(fun q=>M.mem q D∧H q):=by
    funext q;apply propext
    rw [←gread]
    exact (vp_standard_stage_generic CM hw p.nw af prod comp idx sub p.stage.stage small map spec gen q).trans
      (and_congr_right fun _=>(read q).symm)
  obtain ⟨g0,i,_,ig⟩:=vp_native_stage_extension CM hw od sub high small hg
  obtain ⟨b,bg⟩:=g0.inhabited
  obtain ⟨j0,ck,jf,ji⟩:=check_map_l (Levy.poset Z small) Z g0 bg
  let j:FullMap M (extension_l M Z D T0 D (fun q=>M.mem q D∧H q)):=⟨j0,ji,jf⟩
  have jg a:Gval_d M D T0 D (fun q=>M.mem q D∧H q) a (j.map a):=
    (gval_check_map_l (Levy.poset Z small) Z g0 bg j0 ck a (j0 a)).mpr rfl
  have comm a:i.map (j.map a)=u.map a:=Gval_d.unique_l (Levy.poset Z high) Z hg (ig _ _ (jg a)) (ug a)
  let s:OrdinaryHCStage (w:=w) (δ:=lam) CM u:=⟨δ,δl,K0,D,T0,small,g0,j,i,jg,comm⟩
  let O:=p.stage.stage.order_l Z
  let O0:=Levy.poset Z small
  have gg:Generic_d M D T0 D (Push_generic_d D T0 F (fun q=>M.mem q p.C∧G q)):=same.symm ▸ g0
  have iso:=map.ground_l Z O O0 gg
  rw [show Pull_generic_d M F (Push_generic_d D T0 F (fun q=>M.mem q p.C∧G q))=(fun q=>M.mem q p.C∧G q)
    from map.pull_push_l Z O O0 p.g,same] at iso
  exact ⟨s,succ,iso⟩
#print axioms zhu_native_born_standard_stage
end UltimateL.RouteCol
