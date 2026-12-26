import UBDerivedLevyPrefixBirth
import ColumnZhuReplaceLevyLowSliceReceipt
import UltimateL_WoodinDerivedHCUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {W X:Structure.{0}}(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
variable {w lam K P L:W.Domain}{F:X.Domain}(j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) F)
local_alias "Y" => extension_l W Z P L P (fun p=>X.mem (j.map p) F)
variable (u:FullMap W Y)
include CW ZX in
/-- Actual standard collapse over the literal earlier born stage.
The residual low block is replaced by a full low block at a genuine
later cardinal. The original full quotient and *all* bounded-stage
real images are unchanged, with checked original ground commutation. -/
theorem zhu_born_standard_residual
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)(high:Levy Z w lam K P L)
    (gen:Generic_d W P L P G)
    (ug:∀a,Gval_d W P L P G a (u.map a))
    (r:FullMap Y X)(rg:∀a y,Gval_d W P L P G a y→r.map y=j.map a)
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CW u)
    {Rstar:Y.Domain}
    (bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam F x)
    {κ a:s.model.Domain}
    (big:s.model.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) κ)
    (above:s.model.mem (s.j.map s.α) κ)(succ:s.model.SuccessorOf a κ)(al:s.model.mem a (s.j.map lam)):
    let ZS:=ZFC.models_zf_l s.zfc
    ∃ K1 P1 L1:s.model.Domain, Levy ZS (s.j.map w) (s.j.map lam) K1 P1 L1∧
    ∃ F1:X.Domain,∃ k0:FullMap s.model Y,
      (∀a,k0.map (s.j.map a)=u.map a)∧
      ∃ _g1:Generic_d s.model P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1),
      ∃ t:FullMap (extension_l s.model ZS P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1)) Y,
        Function.Surjective t.map∧
        (∀a y,Gval_d s.model P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1) a y→t.map y=k0.map a)∧
        ∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal ZS (k0.composed r) (s.j.map w) (s.j.map lam) F1 x:=by
  let S:=s.model
  let ZS:=ZFC.models_zf_l s.zfc
  let ZY:=preserves_zf_l (Levy.poset Z high) Z gen
  let h:=fun p=>W.mem p s.P₀∧G p
  have oa:=ol.mem s.lt
  let low:=zhu_levy_prefix_slice Z ol oa (ol.transitive.memberSubset s.lt) high.positions s.low
  let whole:ZhuLevySlice Z w lam K lam P L:=⟨high.positions,high.conditions,high.order⟩
  obtain ⟨_,D,A,U,dr,rest,j0,jg,Jg,kg,tread,iso⟩:=zhu_levy_prefix_factor Z hw ol oa (ol.transitive.memberSubset s.lt) high s.low gen
  have jj:j0=s.j:=by
    have eq:j0.map=s.j.map:=funext fun a=>Gval_d.unique_l (Levy.poset Z s.low) Z s.gen (jg a) (s.ground a)
    have ext : ∀{a b:FullMap W S},a.map=b.map→a=b:=by
      intro a b h;cases a;cases b;cases h;rfl
    exact ext eq
  subst j0
  let E0:=extension_l S ZS (s.j.map A) (s.j.map U) (s.j.map A) Jg
  have wh:S.IsOmega (s.j.map w):=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  have olam:S.IsOrdinal (s.j.map lam):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZS) s.j.map s.j.inj s.j.full).mp ol
  let s0:=zhu_levy_slice_image Z ZS s.j hw wh rest
  have cardD ξ:S.mem ξ (s.j.map D)↔S.mem ξ (s.j.map lam)∧¬S.mem ξ (s.j.map s.α):=by
    constructor
    · intro h
      obtain ⟨d,dd,rfl⟩:=(s.j.full D ξ).mp h
      exact ⟨s.j.mem.mpr ((dr d).mp dd).1,fun ha=>((dr d).mp dd).2 (s.j.mem.mp ha)⟩
    · rintro ⟨hl,ha⟩
      obtain ⟨d,dl,rfl⟩:=(s.j.full lam ξ).mp hl
      exact s.j.mem.mpr ((dr d).mpr ⟨dl,fun hd=>ha (s.j.mem.mpr hd)⟩)
  have oκ:=big.1.1
  have κa:S.mem κ a:=(succ κ).mpr (.inr (fun _=>Iff.rfl))
  have klam:=olam.transitive a al κ κa
  have oα:S.IsOrdinal (s.j.map s.α):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZS) s.j.map s.j.inj s.j.full).mp oa
  have αa:S.mem (s.j.map s.α) a:=(olam.mem al).transitive κ κa _ above
  obtainₛ D0,d0:=⟪ξ∈ (s.j.map D) | ξ∈a⟫
  obtainₛ Dh,dh:=⟪ξ∈ (s.j.map lam) | ¬ξ∈a⟫
  obtain ⟨K1,P1,L1,high1⟩:=levy_exists ZS (s.j.map w) (s.j.map lam)
  have eqK:K1=s.j.map K:=ZS.1.eq_of_same_members _ _ fun p=>(high1.positions p).trans (s0.positions p).symm
  subst K1
  let s1:ZhuLevySlice ZS (s.j.map w) (s.j.map lam) (s.j.map K) (s.j.map lam) P1 L1:=⟨high1.positions,high1.conditions,high1.order⟩
  obtain ⟨Q0,T0,l0⟩:=zhu_levy_slice_exists ZS (D:=D0) s0.positions
  obtain ⟨Q1,T1,l1⟩:=zhu_levy_slice_exists ZS (D:=a) s0.positions
  obtain ⟨Ah,Uh,hi⟩:=zhu_levy_slice_exists ZS (D:=Dh) s0.positions
  have su0:S.MemberSubset D0 a:=fun ξ h=>((d0 ξ).mp h).2
  have su1:S.MemberSubset a (s.j.map lam):=olam.transitive.memberSubset al
  have suD:S.MemberSubset D0 (s.j.map lam):=fun ξ h=>su1 _ (su0 _ h)
  have pt0 ξ:S.mem ξ (s.j.map D)↔S.mem ξ D0∨S.mem ξ Dh:=by
    constructor
    · intro h;by_cases ha:S.mem ξ a
      · exact .inl ((d0 ξ).mpr ⟨h,ha⟩)
      · exact .inr ((dh ξ).mpr ⟨((cardD ξ).mp h).1,ha⟩)
    · rintro (h|h)
      · exact ((d0 ξ).mp h).1
      · obtain ⟨hl,ha⟩:=(dh ξ).mp h
        exact (cardD ξ).mpr ⟨hl,fun h=>ha ((olam.mem al).transitive _ αa _ h)⟩
  have pt1 ξ:S.mem ξ (s.j.map lam)↔S.mem ξ a∨S.mem ξ Dh:=by
    constructor
    · intro h;by_cases ha:S.mem ξ a
      · exact .inl ha
      · exact .inr ((dh ξ).mpr ⟨h,ha⟩)
    · exact fun h=>h.elim (su1 _) (fun h=>((dh ξ).mp h).1)
  have dj0 ξ (h:S.mem ξ D0):¬S.mem ξ Dh:=fun ha=>((dh ξ).mp ha).2 (su0 _ h)
  have dj1 ξ (h:S.mem ξ a):¬S.mem ξ Dh:=fun ha=>((dh ξ).mp ha).2 h
  have kd:S.mem κ (s.j.map D):=(cardD κ).mpr ⟨klam,fun h=>KP.mem_irrefl_d (ZF.modelsKP ZS) (s.j.map s.α) (oα.transitive _ h _ above)⟩
  have κ0:S.mem κ D0:=(d0 κ).mpr ⟨kd,κa⟩
  obtain ⟨G1,g1,iso1,same,ilow⟩:=zhu_replace_levy_low_slice_with_receipt s.zfc wh olam big succ s0 s1 l0 l1 hi
    pt0 pt1 dj0 dj1 su0 (fun _ h=>h) suD su1 κ0 κa high1 kg
  obtain ⟨t0,to0,o0⟩:=zhu_residual_iso_full iso.symm_l
  obtain ⟨t1,to1,o1⟩:=zhu_residual_iso_full iso1.symm_l
  let O0:=s0.poset ZS
  let O1:=s1.poset ZS
  obtain ⟨p0,gp0⟩:=kg.inhabited
  obtain ⟨k',ck,kf,ki⟩:=check_map_l O0 ZS kg gp0
  let k:FullMap S E0:=⟨k',ki,kf⟩
  have kg' a:Gval_d S (s.j.map A) (s.j.map U) (s.j.map A) Jg a (k.map a):=(gval_check_map_l O0 ZS kg gp0 k' ck a (k' a)).mpr rfl
  let k0:=k.composed t0
  let kX:=k0.composed r
  have comm a:k0.map (s.j.map a)=u.map a:=Gval_d.unique_l (Levy.poset Z high) Z gen ((o0 a _).mp (kg' (s.j.map a))) (ug a)
  have commX a:kX.map (s.j.map a)=j.map a:=(congrArg r.map (comm a)).trans (rg a _ (ug a))
  let rr:=t0.composed r
  have rrg a y (hy:Gval_d S (s.j.map A) (s.j.map U) (s.j.map A) Jg a y):rr.map y=kX.map a:=
    congrArg rr.map (Gval_d.unique_l O0 ZS kg hy (kg' a))
  let t:=t1.composed t0
  let tr:=t.composed r
  have tg a y (hy:Gval_d S P1 L1 P1 G1 a y):t.map y=k0.map a:=
    congrArg t0.map (Gval_d.unique_l O0 ZS kg ((o1 a y).mp hy) (kg' a))
  have trg a y (hy:Gval_d S P1 L1 P1 G1 a y):tr.map y=kX.map a:=congrArg r.map (tg a y hy)
  obtain ⟨p1,gp1⟩:=g1.inhabited
  obtain ⟨b',cb,bf,bi⟩:=check_map_l O1 ZS g1 gp1
  let b:FullMap S (extension_l S ZS P1 L1 P1 G1):=⟨b',bi,bf⟩
  have bg a:Gval_d S P1 L1 P1 G1 a (b.map a):=(gval_check_map_l O1 ZS g1 gp1 b' cb a (b' a)).mpr rfl
  obtain ⟨F0,fr,_⟩:=g1.value_set_l ZS O1 b.map bg
  let F1:=tr.map F0
  have readG q:X.mem (kX.map q) F1↔G1 q:=by
    rw [←trg q _ (bg q)]
    exact tr.mem.trans ⟨fun h=>by obtain ⟨p,hp,eq⟩:=(fr (b.map q)).mp h;exact b.inj eq ▸ hp,
      fun h=>(fr (b.map q)).mpr ⟨q,h,rfl⟩⟩
  have EqG:(fun p=>X.mem (r.map (k0.map p)) F1)=G1:=funext fun p=>propext (readG p)
  have births x:ZhuSliceBirth Z j w lam K lam G x↔ZhuSliceBirth ZS kX (s.j.map w) (s.j.map lam) (s.j.map K) (s.j.map lam) G1 x:=by
    have eq:=zhu_prefix_birth_iff Z ZX j hw ol s.lt whole low rest dr gen s.gen s.j s.ground kg tread kX commX r rg rr rrg (x:=x)
    have right0:=zhu_slice_birth_replace ZS ZX kX wh olam al s0 s1 l0 l1 hi pt0 pt1 dj0 dj1 su0 (fun _ h=>h) kg g1 same ilow rr rrg (x:=x)
    have right1:=zhu_slice_birth_replace ZS ZX kX wh olam al s1 s0 l1 l0 hi pt1 pt0 dj1 dj0 (fun _ h=>h) su0 g1 kg
      (fun p hp=>(same p hp).symm) ilow.symm_l tr trg (x:=x)
    exact eq.trans ⟨right0,right1⟩
  have tonto:Function.Surjective t.map:=to0.comp to1
  have step:∃ _gg:Generic_d S P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1),
      ∃i:FullMap (extension_l S ZS P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1)) X,
        (∀a y,Gval_d S P1 L1 P1 (fun p=>X.mem (r.map (k0.map p)) F1) a y→i.map y=kX.map a):=by
    rw [EqG]; exact ⟨g1,tr,trg⟩
  obtain ⟨gg,tr',trg'⟩:=step
  have final x:X.mem x (r.map Rstar)↔VpNativeBoundedReal ZS kX (s.j.map w) (s.j.map lam) F1 x:=by
    have z:=zhu_standard_birth_iff s.zfc ZX kX (x:=x) wh olam high1 gg tr' trg'
    change VpNativeBoundedReal ZS kX (s.j.map w) (s.j.map lam) F1 x↔
      ZhuSliceBirth ZS kX (s.j.map w) (s.j.map lam) (s.j.map K) (s.j.map lam) (fun p=>X.mem (r.map (k0.map p)) F1) x at z
    rw [EqG] at z
    exact (bounded x).trans ((zhu_standard_birth_iff CW ZX j hw ol high gen r rg).trans ((births x).trans z.symm))
  refine ⟨s.j.map K,P1,L1,high1,F1,k0,comm,?_⟩
  rw [EqG]
  exact ⟨g1,t,tonto,tg,final⟩
#print axioms zhu_born_standard_residual
end UltimateL.RouteCol
