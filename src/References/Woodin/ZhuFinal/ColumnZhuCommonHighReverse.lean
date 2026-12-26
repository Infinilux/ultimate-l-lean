import ColumnZhuHighPrefixPullback
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

include CM in
/-- Every actual symmetric real of the old high rank's genuine
full H extension is a literal member of the evaluated high rank.
The arbitrary prefix in Rp_bg is pulled back to the original
condition carrier, projected from a cofinal actually born long
filter, and read through its true small high background. -/
theorem zhu_common_high_reverse
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {m D η0 P R P0 R0 ninit Hinit:M.Domain}(rank:V_d I m D)
    (above:M.mem w m)(reg:M.IsRegularCardinal I m)(strong:M.IsStrongLimitCardinal I m)
    (high:ZhuHighRankPair CM S D)
    (av:M.mem η D)(pv:M.mem P D)(ae:Rd_entry_d η η0 S.F0)
    (prod:Fp_product_d Z w η P R)(pe:Rd_entry_d P P0 S.F0)(re:Rd_entry_d R R0 S.F0)
    (H:ZhuCommonH CM S P0 R0 ninit Hinit)
    (B:ZhuLowBackground CM high.old P0 R0 H.H)
    (av0:M.mem η0 high.old)
    (hwN:(smdl_structure_l I (R:=B.T) B.source.1.2.1).IsOmega ⟨w,high.oldw⟩)
    {U:(smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain}
    (fnN:(smdl_structure_l I (R:=B.T) B.source.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l B.native))) ⟨η0,av0⟩ ⟨w,high.oldw⟩ U)
    (prodN:Fp_product_d (ZFC.models_zf_l B.native) ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨P0,B.qD⟩ ⟨R0,B.rD⟩)
    {y:M.Domain}
    (real:Rp_bg_d Z B.source (ZFC.models_zf_l B.native) ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨R0,B.rD⟩ H.H y):
    M.mem y high.moved:=by
  let N:=smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ:=ZFC.models_zf_l B.native
  let J:=kp_pair_l (ZF.modelsKP NZ)
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,smem_full_l I B.source B.transitive⟩
  obtain ⟨fy,n0,C0,Rn0,E0,K,nw,short,projection,code⟩:=real
  -- The real-code domain E0 in Rp_bg is immaterial only after
  -- identifying it with the literal natural domain of the source.
  have nw0:M.mem n0.val w:=(B.source.2 n0.val w).mp nw |>.2.2
  obtain ⟨_,Cn,Rn,b,old,ce⟩:=zhu_high_prefix_pullback CM S hw rank above reg strong high
    av pv ae fn prod B av0 nw short
  have psub:=zhu_collapsed_prefix_subset CM S prod nw0 old pe ce
  obtain ⟨K',projection',kg'⟩:=Smem_d.product_project_l Z B.source B.transitive NZ hwN nw fnN prodN short B.gset
  have eqK:K'=K:=Z.1.eq_of_same_members _ _ fun p=>(projection' p).trans (projection p).symm
  have kg:Gset_d C0.val Rn0.val C0.val high.old K:=eqK ▸ kg'
  have pr:∀p,M.mem p K↔Fp_project_d I C0.val (fun q=>M.mem q H.H) p:=by
    intro p
    refine (projection p).trans ⟨?_,?_⟩
    · rintro ⟨pp,q,qh,qp⟩
      exact ⟨pp,q,qh,(zhu_collapsed_prefix_order CM S hw prod pe re (H.proper q qh) (psub p pp)).mp qp⟩
    · rintro ⟨pp,q,qh,qp⟩
      exact ⟨pp,q,qh,(zhu_collapsed_prefix_order CM S hw prod pe re (H.proper q qh) (psub p pp)).mpr qp⟩
  obtain ⟨i,s,l,F,is,sp,nl⟩:=H.cofinal n0.val nw0
  obtain ⟨l',F',sp',row⟩:=(H.run.state s).mp (H.run.f.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M sp sp'
  obtain ⟨lw,born,Cl,Rl,bl,Cl0,Rl0,large,cle,rle,lg⟩:=row
  obtain ⟨lv,cv,rv,longRt⟩:=zhu_high_fp_prefix CM S hw rank above reg strong high av av0 ae pv prod lw large cle rle
  let ln:N.Domain:=⟨l,lv⟩
  let LC:N.Domain:=⟨Cl0,cv⟩
  let LR:N.Domain:=⟨Rl0,rv⟩
  let hn:Nonempty {x // M.mem x high.old}:=⟨⟨w,high.oldw⟩⟩
  let Nrt:=rt_model_l high.old hn
  let Zrt:=ZFC.models_zf_l high.oldZF
  let τ:Env Nrt 5:=⟨fun j=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨l,lv⟩,⟨Cl0,cv⟩,⟨Rl0,rv⟩].get j,fun _=>⟨w,high.oldw⟩⟩
  let σ:Env N 5:=⟨τ.bound,τ.free⟩
  let φ:=fp_prefix_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have longN:Fp_prefix_d NZ ⟨w,high.oldw⟩ ⟨η0,av0⟩ ln LC LR:=
    (fp_prefix_sat_l NZ σ ..).mp ((smem_formula_l I B.source hn φ τ).mp ((fp_prefix_sat_l Zrt τ ..).mpr longRt))
  have dW:M.MemberSubset high.old S.W0:=S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2
  have lg0:Gset_d Cl0 Rl0 Cl0 high.old F:=
    ⟨lg.proper,lg.inhabited,lg.upward,lg.directed,fun p hp X xD dense=>lg.meets p hp X (dW X xD) dense⟩
  have g:=((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨P0,B.qD⟩ ⟨R0,B.rD⟩ ⟨P0,B.qD⟩ H.H).mp B.gset).2
  have lgN:=((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    LC LR LC F).mp lg0).2
  have nlN:N.MemberSubset n0 ln:=by
    intro q hq
    have qn: M.mem q.val n0.val:=(B.source.2 q.val n0.val).mp hq |>.2.2
    exact (B.source.2 q.val l).mpr ⟨q.property,lv,((hw.isOrdinal (ZF.modelsKP Z)).mem lw).transitive n0.val nl q.val qn⟩
  have same:=zhu_nested_projection_image CM NZ e hwN nw fnN short longN prodN nlN
    H.proper (fun p hp=>(lg.proper p hp).1) g lgN (H.contains i s l F is sp)
  have read:∀p,M.mem p K↔Fp_project_d I C0.val (fun q=>M.mem q F) p:=
    fun p=>(pr p).trans (same p)
  have qr p (hp:M.mem p C0.val):M.IsSetRelation I p:=
    zhu_product_collapsed_condition CM S hw prod pe (psub p hp)
  have kb:=zhu_born_prefix_projection CM S hw fn woodin inc nw0 old ce born qr read
  have order:Cond_order_d M C0.val Rn0.val C0.val:=
    image_cond_order_l (ZF.modelsKP NZ) Z.1 e.map e.inj e.full (short.order_l NZ)
  obtain ⟨BH⟩:=zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF C0.property Rn0.property order kg
  have yH:=zhu_bg_fn_member CM BH high.oldw E0.property fy code
  have rel:ZhuNatRelation w y:=by
    intro p py
    obtain ⟨a,b,pair⟩:=(fn0_function_l (ZF.modelsKP Z) fy).1.1 p py
    have ab:Rd_entry_d a b y:=⟨p,pair,py⟩
    exact ⟨a,(fy.bound_l ab).1,b,(fy.bound_l ab).2,pair⟩
  have yborn:=zhu_reverse_low_birth CM S hw fn woodin inc nw0 old ce BH high.oldw dW kb yH rel
  obtain ⟨a,b,sa,sb,aw,bw,ab,Blo,yL⟩:=zhu_low_born_stage CM S hw fn woodin inc yborn
  exact high.low_background_inside CM S hw rank above reg.isCardinal Blo y yL

#print axioms zhu_common_high_reverse
end UltimateL.RouteCol
