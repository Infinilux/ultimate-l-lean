import ColumnZhuActualIsoLiftValues
import UBDerivedProductReverse

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

/-- Replace the actual low product coordinate by an equivalent low
forcing and retain the very same high coordinate filter. The
whole product extensions are isomorphic over every checked ground
object, and the literal high projection of the generic is unchanged. -/
theorem zhu_replace_first_product_with_low
    {Q0 T0 Q1 T1 P U C0 R0 C1 R1 b0 b1:M.Domain}
    (prod0:Prod_d Z Q0 T0 P U C0 R0)(prod1:Prod_d Z Q1 T1 P U C1 R1)
    (O0:Cond_order_d M Q0 T0 Q0)(O1:Cond_order_d M Q1 T1 Q1)(L:Cond_order_d M P U P)
    (OC0:Cond_order_d M C0 R0 C0)(OC1:Cond_order_d M C1 R1 C1)
    (b0Q:M.mem b0 Q0)(top0:∀p,M.mem p Q0→Entry_d M p b0 T0)
    (b1Q:M.mem b1 Q1)(top1:∀p,M.mem p Q1→Entry_d M p b1 T1)
    (replace:∀{H0:M.Domain→Prop},Generic_d M Q0 T0 Q0 H0→
      ∃ H1:M.Domain→Prop,Generic_d M Q1 T1 Q1 H1∧
        Miso_over_d (extension_l M Z Q0 T0 Q0 H0) (extension_l M Z Q1 T1 Q1 H1)
          (Gval_d M Q0 T0 Q0 H0) (Gval_d M Q1 T1 Q1 H1))
    {G0:M.Domain→Prop}(g0:Generic_d M C0 R0 C0 G0):
    ∃ G1:M.Domain→Prop,Generic_d M C1 R1 C1 G1∧
      Miso_over_d (extension_l M Z C0 R0 C0 G0) (extension_l M Z C1 R1 C1 G1)
        (Gval_d M C0 R0 C0 G0) (Gval_d M C1 R1 C1 G1)∧
      (∀ p,(∃c q,G0 c∧KPair_d M c q p)↔(∃c q,G1 c∧KPair_d M c q p))∧
      ∃ H0 H1:M.Domain→Prop,
        (∀q,H0 q↔∃c p,G0 c∧KPair_d M c q p)∧
        (∀q,H1 q↔∃c p,G1 c∧KPair_d M c q p)∧
        Miso_over_d (extension_l M Z Q0 T0 Q0 H0) (extension_l M Z Q1 T1 Q1 H1)
          (Gval_d M Q0 T0 Q0 H0) (Gval_d M Q1 T1 Q1 H1):=by
  obtain ⟨H0,h0,b0H,j0,ck0,jg0,K0,kg0,rows0,hproj0,iso0⟩:=
    zhu_product_reverse Z prod0 O0 L OC0 b0Q top0 g0
  obtain ⟨H1,h1,iso⟩:=replace h0
  obtain ⟨q,qH⟩:=h1.inhabited
  have b1H:=h1.upward q b1 qH b1Q (top1 q (h1.proper q qH).1)
  obtain ⟨j1',ck1,j1f,j1i⟩:=check_map_l O1 Z h1 b1H
  let j1:FullMap M (extension_l M Z Q1 T1 Q1 H1):=⟨j1',j1i,j1f⟩
  have jg1 a:Gval_d M Q1 T1 Q1 H1 a (j1.map a):=
    (gval_check_map_l O1 Z h1 b1H j1' ck1 a (j1' a)).mpr rfl
  let E0:=extension_l M Z Q0 T0 Q0 H0
  let E1:=extension_l M Z Q1 T1 Q1 H1
  let Z0:=preserves_zf_l O0 Z h0
  let Z1:=preserves_zf_l O1 Z h1
  obtain ⟨f,mem,inj,onto,over⟩:=iso
  have same a:f (j0.map a)=j1.map a:=((over a _).mp (jg0 a)).unique_l O1 Z h1 (jg1 a)
  have iso1:Miso_over_d E0 E1 (fun a v=>j0.map a=v) (fun a v=>j1.map a=v):=
    ⟨f,mem,inj,onto,fun a v=>⟨fun ev=>ev ▸ (same a).symm,fun ev=>inj ((same a).trans ev)⟩⟩
  let H:=fun p:M.Domain=>K0 (j0.map p)
  have heq:Em_generic_d j0.map H=K0:=funext fun v=>propext ⟨by
      rintro ⟨p,hp,rfl⟩;exact hp,
      fun hv=>by obtain ⟨p,_,rfl⟩:=(j0.full P v).mp (kg0.proper v hv).1;exact ⟨p,hv,rfl⟩⟩
  have o0:Cond_order_d E0 (j0.map P) (j0.map U) (j0.map P):=
    image_cond_order_l (ZF.modelsKP Z) Z0.1 j0.map j0.inj j0.full L
  have o1:Cond_order_d E1 (j1.map P) (j1.map U) (j1.map P):=
    image_cond_order_l (ZF.modelsKP Z) Z1.1 j1.map j1.inj j1.full L
  have kg':Generic_d E0 (j0.map P) (j0.map U) (j0.map P) (Em_generic_d j0.map H):=heq.symm ▸ kg0
  obtain ⟨kg1,lift⟩:=Miso_over_d.iterate_l Z0 Z1 iso1 o0 kg'
  let K1:=Em_generic_d j1.map H
  have kread p:K1 (j1.map p)↔K0 (j0.map p):=
    ⟨by rintro ⟨q,hq,eq⟩;exact j1.inj eq ▸ hq,fun hp=>⟨p,hp,rfl⟩⟩
  have lift' : Miso_over_d (extension_l E0 Z0 (j0.map P) (j0.map U) (j0.map P) K0)
      (extension_l E1 Z1 (j1.map P) (j1.map U) (j1.map P) K1)
      (fun a=>Gval_d E0 (j0.map P) (j0.map U) (j0.map P) K0 (j0.map a))
      (fun a=>Gval_d E1 (j1.map P) (j1.map U) (j1.map P) K1 (j1.map a)):=heq ▸ lift
  obtain ⟨g1,endIso⟩:=prod1.extension_l Z O1 L OC1 top1 h1 b1H j1.map ck1
    (fun _ _ _ _=>Iff.rfl) o1 kg1
  let G1:=Prod_generic_d Z C1 j1.map K1
  have result:=iso0.trans_l (lift'.trans_l endIso.symm_l)
  have high p:(∃c q,G0 c∧KPair_d M c q p)↔(∃c q,G1 c∧KPair_d M c q p):=by
    have left:(∃c q,G0 c∧KPair_d M c q p)↔M.mem p P∧K0 (j0.map p):=by
      constructor
      · rintro ⟨c,q,gc,cp⟩
        obtain ⟨cc,q',p',cp',hq,hp⟩:=(rows0 c).mp gc
        obtain ⟨rfl,rfl⟩:=kpair_injective_l M cp cp'
        obtain ⟨qq,qQ,pp,pP,proof⟩:=(prod0.pair c).mp cc
        exact ⟨(kpair_injective_l M cp proof).2.symm ▸ pP,hp⟩
      · rintro ⟨pp,hp⟩
        obtain ⟨q,hq⟩:=h0.inhabited
        obtain ⟨c,cp⟩:=I.total q p
        exact ⟨c,q,(rows0 c).mpr ⟨(prod0.pair c).mpr ⟨q,(h0.proper q hq).1,p,pp,cp⟩,q,p,cp,hq,hp⟩,cp⟩
    have right:(∃c q,G1 c∧KPair_d M c q p)↔M.mem p P∧K1 (j1.map p):=by
      constructor
      · rintro ⟨c,q,⟨cc,q',p',cp',hq,hp⟩,cp⟩
        obtain ⟨rfl,rfl⟩:=kpair_injective_l M cp cp'
        obtain ⟨qq,qQ,pp,pP,proof⟩:=(prod1.pair c).mp cc
        exact ⟨(kpair_injective_l M cp proof).2.symm ▸ pP,hp⟩
      · rintro ⟨pp,hp⟩
        obtain ⟨q,hq⟩:=h1.inhabited
        obtain ⟨c,cp⟩:=I.total q p
        exact ⟨c,q,⟨(prod1.pair c).mpr ⟨q,(h1.proper q hq).1,p,pp,cp⟩,q,p,cp,hq,hp⟩,cp⟩
    exact left.trans ((and_congr_right fun _=>(kread p).symm).trans right.symm)
  have hproj1 q:H1 q↔∃c p,G1 c∧KPair_d M c q p:=by
    constructor
    · intro hq
      obtain ⟨p,hp⟩:=kg1.inhabited
      obtain ⟨p',pP,rfl⟩:=(j1.full P p).mp (kg1.proper p hp).1
      obtain ⟨c,cp⟩:=I.total q p'
      exact ⟨c,p',⟨(prod1.pair c).mpr ⟨q,(h1.proper q hq).1,p',pP,cp⟩,q,p',cp,hq,hp⟩,cp⟩
    · rintro ⟨c,p,⟨_,q',p',cp',hq,_⟩,cp⟩
      exact (kpair_injective_l M cp' cp).1 ▸ hq
  exact ⟨G1,g1,result,high,H0,H1,hproj0,hproj1,⟨f,mem,inj,onto,over⟩⟩

#print axioms zhu_replace_first_product_with_low
end UltimateL.RouteCol
