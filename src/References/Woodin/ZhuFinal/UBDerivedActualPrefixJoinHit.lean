import UBDerivedPrefixRealCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000

include ZW ZE in
/-- Compose a prescribed prefix generic with a genuine generic of its
fixed finite tail. The longer prefix is realized literally as an
ambient filter, and its projection to the old prefix is exactly the
given filter. All values in the two-step extension are retained. -/
theorem vp_actual_prefix_join_hit (j : FullMap W E)
    {ω A n l C R P T W₀ b d D U J₀ V F : W.Domain}
    (short : Fp_prefix_d ZW ω A n C R) (long : Fp_prefix_d ZW ω A l P T)
    (hw : W.IsOmega ω) (hl : W.mem l ω)
    (fa : W.IsSetFunctionFromTo J A ω W₀)
    (hb : W.mem b C) (top : ∀q,W.mem q C→Entry_d W q b R)
    (tail : Ft_order_d ZW n b P D U)
    (pair : Prod_d ZW C R D U J₀ V) (OP : Cond_order_d W J₀ V J₀)
    (map : Dmap_d J₀ V J₀ P T P F)
    (graph : ∀ v p,Entry_d W v p F↔W.mem v J₀∧∃ q t,KPair_d W v q t∧Ft_join_d n q t p)
    {H : W.Domain→Prop} (small : Generic_d W C R C H) (bh : H b)
    (k : FullMap W (extension_l W ZW C R C H))
    (checks : ∀ a t,Check_d W b a t→Qval_d W C R C H t (k.map a))
    (i : FullMap (extension_l W ZW C R C H) E)
    (align : ∀ a,i.map (k.map a)=j.map a)
    {G : (extension_l W ZW C R C H).Domain→Prop}
    (gen : Generic_d (extension_l W ZW C R C H) (k.map D) (k.map U) (k.map D) G)
    (r : FullMap (extension_l (extension_l W ZW C R C H)
      (preserves_zf_l (short.order_l ZW) ZW small) (k.map D) (k.map U) (k.map D) G) E)
    (rground : ∀ a y,Gval_d (extension_l W ZW C R C H) (k.map D) (k.map U) (k.map D) G a y→r.map y=i.map a) :
    ∃ K,E.MemberSubset K (j.map P)∧
      (∀ p q t,W.mem p P→H q→G (k.map t)→Ft_join_d n q t p→E.mem (j.map p) K)∧
      (∀ p,W.mem p C→(H p↔∃ q,E.mem (j.map q) K∧Fp_le_d J q p))∧
      ∃ (_ : Generic_d W P T P (fun q=>E.mem (j.map q) K)),
        ∃ s : FullMap (extension_l W ZW P T P (fun q=>E.mem (j.map q) K)) E,
          (∀ a y,Gval_d W P T P (fun q=>E.mem (j.map q) K) a y→s.map y=j.map a)∧
          ∀ x : (extension_l (extension_l W ZW C R C H)
            (preserves_zf_l (short.order_l ZW) ZW small) (k.map D) (k.map U) (k.map D) G).Domain,
              ∃ y,s.map y=r.map x := by
  -- Keep the existing public parameter for compatibility.
  have _ := d
  have _ := hb
  let W' := extension_l W ZW C R C H
  let Z' := preserves_zf_l (short.order_l ZW) ZW small
  let Q := extension_l W' Z' (k.map D) (k.map U) (k.map D) G
  have TO := image_cond_order_l KW Z'.1 k.map k.inj k.full (tail.order_l ZW)
  obtain ⟨prodG,iso⟩ := pair.extension_l ZW (short.order_l ZW) (tail.order_l ZW) OP top small bh
    k.map checks (fun _ _ _ _=>Iff.rfl) TO gen
  let B := extension_l W ZW J₀ V J₀ (Prod_generic_d ZW J₀ k.map G)
  obtain ⟨f,mem,fi,fs,fg⟩ := iso
  have full a y : Q.mem y (f a)↔∃ b,B.mem b a∧f b=y := by
    obtain ⟨b,rfl⟩ := fs y
    exact (mem b a).symm.trans ⟨fun h=>⟨b,h,rfl⟩,fun ⟨c,h,eq⟩=>fi eq ▸ h⟩
  let r' : FullMap B E := ⟨r.map ∘ f,r.inj.comp fi,by
    intro a y
    constructor
    · intro h
      obtain ⟨v,va,rfl⟩ := (r.full (f a) y).mp h
      obtain ⟨b,ba,rfl⟩ := (full a v).mp va
      exact ⟨b,ba,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      exact r.mem.mpr ((mem b a).mp ba)⟩
  have rg a y (h : Gval_d W J₀ V J₀ (Prod_generic_d ZW J₀ k.map G) a y) :
      r'.map y=j.map a :=
    (rground (k.map a) (f y) ((fg a y).mp h)).trans (align a)
  obtain ⟨pTop,pP,topP⟩ := long.top_l ZW hw hl fa
  obtain ⟨K,Ksub,read,kg,s,sg,same⟩ :=
    vp_actual_dense_push ZW ZE j OP (long.order_l ZW) map pP topP prodG r' rg
  refine ⟨K,Ksub,?_,?_,kg,s,sg,fun x=>?_⟩
  · intro p q t pp hq gt join
    have qC := (small.proper q hq).1
    have tD := k.mem.mp (gen.proper _ gt).1
    obtain ⟨v,vp⟩ := J.total q t
    have hv := (pair.pair v).mpr ⟨q,qC,t,tD,vp⟩
    have vr := (graph v p).mpr ⟨hv,q,t,vp,join⟩
    exact (read p).mpr ⟨pp,v,p,⟨hv,q,t,vp,hq,gt⟩,vr,(long.order_l ZW).refl p pp⟩
  · intro p pC
    constructor
    · intro hp
      obtain ⟨t,gt⟩ := gen.inhabited
      obtain ⟨t,ht,rfl⟩ := (k.full D t).mp (gen.proper t gt).1
      obtain ⟨v,pt⟩ := J.total p t
      have hv := (pair.pair v).mpr ⟨p,pC,t,ht,pt⟩
      obtain ⟨r,vr⟩ := map.total v hv (fun h=>KP.mem_irrefl_d KW J₀ (h ▸ hv))
      obtain ⟨_,q,t',qt,joined⟩ := (graph v r).mp vr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W qt pt
      have rP := (map.domain v r vr).2.1
      have rK := (read r).mpr ⟨rP,v,r,⟨hv,q,t',qt,hp,gt⟩,vr,(long.order_l ZW).refl r rP⟩
      exact ⟨r,rK,fun i s is=>⟨s,(joined.2 i s).mpr (Or.inl is),fun _ h=>h⟩⟩
    · rintro ⟨q,qK,qp⟩
      obtain ⟨_,v,r,⟨hv,a,t,at',ah,_⟩,vr,rq⟩ := (read q).mp qK
      obtain ⟨_,a',t',at'',joined⟩ := (graph v r).mp vr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W at' at''
      have aC := (small.proper a ah).1
      have fq := (short.conditions a).mp aC
      have cut := joined.prefix_l ZW fq.function.1 fq.domain
      have rp := (((long.order r q).mp rq).2.2).trans_l J qp
      have ap : Fp_le_d J a p := by
        intro i s is
        obtain ⟨t,it,st⟩ := rp i s is
        exact ⟨t,(cut.2 i t).mpr ⟨(((short.conditions p).mp pC).domain i).mpr ⟨s,is⟩,it⟩,st⟩
      exact small.upward a p ah pC ((short.order a p).mpr ⟨aC,pC,ap⟩)
  · obtain ⟨y,eq⟩ := fs x
    obtain ⟨v,vx⟩ := same y
    exact ⟨v,vx.trans (congrArg r.map eq)⟩

#print axioms vp_actual_prefix_join_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
