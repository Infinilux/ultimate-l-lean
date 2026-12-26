import UBDerivedLevyTable
import YesMetaZFC.SetTheory.TransitiveClosure
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

set_predicate VpLevyDecode / vp_levy_decode_m (T i D B L b F R Γ) in W :=
  ⟪∃ t a₁ a₂ a₃ a₄ a₅,entry_sat_l(i,t,T)∧
    KPair_d(t,D,a₁)∧KPair_d(a₁,B,a₂)∧KPair_d(a₂,L,a₃)∧
    KPair_d(a₃,b,a₄)∧KPair_d(a₄,F,a₅)∧KPair_d(a₅,R,Γ)⟫

include CW in
theorem vp_levy_decode_unique {T i D B L b F R Γ D' B' L' b' F' R' Γ':W.Domain}
    (tf:W.IsSetFunction J T)
    (h:VpLevyDecode T i D B L b F R Γ)
    (h':VpLevyDecode T i D' B' L' b' F' R' Γ') :
    D=D'∧B=B'∧L=L'∧b=b'∧F=F'∧R=R'∧Γ=Γ' := by
  obtain ⟨t,a₁,a₂,a₃,a₄,a₅,it,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨t',a₁',a₂',a₃',a₄',a₅',it',h₀',h₁',h₂',h₃',h₄',h₅'⟩ := h'
  obtain rfl := tf.2 i t t' it it'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₀ h₀'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₁ h₁'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₂ h₂'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₃ h₃'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₄ h₄'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W h₅ h₅'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include CW in
theorem vp_levy_decode_at {ω A T U i:W.Domain}
    (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (iw:W.mem i ω) :
    ∃ κ D B L b F R Γ,Entry_d W i κ A∧VpLevyDecode T i D B L b F R Γ∧
      VpLevyInterval A i κ D∧VpLevyBlock Z ω D κ B L∧W.mem b B∧
      (∀ q,W.mem q B→Entry_d W q b L)∧Cond_order_d W B L B∧
      Fseq_space_d J ω κ F∧(∀ p q,Entry_d W p q R↔W.mem p F∧W.mem q F∧W.MemberSubset q p)∧
      Cond_order_d W F R F∧Dmap_d F R F B L B Γ := by
  obtain ⟨t,tU,it⟩ := tf.2.2 i iw
  obtain ⟨κ,D,B,L,b,F,R,Γ,a₁,a₂,a₃,a₄,a₅,ik,hD,p₀,p₁,p₂,p₃,p₄,p₅,
    ⟨bm,bo⟩,bB,top,O,fs,ord,OF,map⟩ := rows i t it
  exact ⟨κ,D,B,L,b,F,R,Γ,ik,⟨t,a₁,a₂,a₃,a₄,a₅,it,p₀,p₁,p₂,p₃,p₄,p₅⟩,
    hD,⟨bm,bo⟩,bB,top,O,fs,ord,OF,(vp_dmap_iff CW).mp map⟩

include CW in
theorem vp_levy_decode_bound {T V i D B L b F R Γ:W.Domain}
    (tc:Tc_d T V) (h:VpLevyDecode T i D B L b F R Γ) :
    W.mem B V∧W.mem F V := by
  -- Keep the existing public parameter for compatibility.
  have _ := CW
  obtain ⟨t,a₁,a₂,a₃,a₄,a₅,it,p₀,p₁,p₂,p₃,p₄,p₅⟩ := h
  obtain ⟨a,pa,aT⟩ := it
  have av := tc.1 T tc.2.1 a aT
  have tv := (trans_kpair_l tc.1 av pa).2
  have a₁v := (trans_kpair_l tc.1 tv p₀).2
  obtain ⟨Bv,a₂v⟩ := trans_kpair_l tc.1 a₁v p₁
  have a₃v := (trans_kpair_l tc.1 a₂v p₂).2
  have a₄v := (trans_kpair_l tc.1 a₃v p₃).2
  exact ⟨Bv,(trans_kpair_l tc.1 a₄v p₄).1⟩

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
set_predicate VpOuterAt / vp_outer_at_m (T n p) in W using I,(Extensional W) :=
  ⟪Formula.satisfies_isFunction_iff(p) ∧ Formula.satisfies_isDomain_iff(n,p)∧
    ∀ i x,entry_sat_l(i,x,p)→∃ D B L b F R Γ,VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧x∈B⟫
end

set_predicate VpOuterLe / vp_outer_le_m (T p q) in W :=
  ⟪∀ i x,entry_sat_l(i,x,q)→∃ y D B L b F R Γ,
    entry_sat_l(i,y,p)∧VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧entry_sat_l(y,x,L)⟫

structure VpOuterProduct (ω T Q S : W.Domain) : Prop where
  conditions : ∀ p,W.mem p Q↔∃ n,W.mem n ω∧VpOuterAt J T n p
  order : ∀ p q,Entry_d W p q S↔W.mem p Q∧W.mem q Q∧VpOuterLe T p q

include CW in
theorem vp_outer_product_exists {ω T:W.Domain} (hw:W.IsOmega ω) :
    ∃ Q S,VpOuterProduct CW ω T Q S := by
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z T
  obtain ⟨W₀,space⟩ := ZF.fseq_space_exists_l J Z hw V
  let ρ : Env W 2 := ⟨fun i=>[ω,T].get i,fun _=>T⟩
  let φ : UnarySchema 2 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 2))
    (vp_outer_at_m (.bound 3) .newest (.bound 1)))}
  have sat p : φ.denote ρ p↔∃ n,W.mem n ω∧VpOuterAt J T n p := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      vp_outer_at_sat_l J Z.1]
    rfl
  obtain ⟨Q,qr⟩ := ZF.separation_exists_d Z φ ρ W₀
  have cond p : W.mem p Q↔∃ n,W.mem n ω∧VpOuterAt J T n p := by
    refine (qr p).trans ⟨fun h=>(sat p).mp h.2,fun h=>⟨?_,(sat p).mpr h⟩⟩
    obtain ⟨n,nw,fn,dom,row⟩ := h
    refine (space p).mpr ⟨n,nw,fn,dom,fun i iw=>?_⟩
    obtain ⟨x,ix⟩ := (dom i).mp iw
    obtain ⟨D,B,L,b,F,R,Γ,decode,xB⟩ := row i x ix
    exact ⟨x,tc.1 B (vp_levy_decode_bound CW tc decode).1 x xB,ix⟩
  let η : Env W 1 := ⟨fun _=>T,fun _=>T⟩
  let ψ : BinarySchema 1 := {code:=closedₛ vp_outer_le_m (.bound 2) (.bound 1) .newest}
  have sat' p q : ψ.denote η p q↔VpOuterLe T p q := by
    simp only [ψ,schema_eval]
    exact vp_outer_le_sat_l Z.1 _ _ _ _
  obtain ⟨S,_,sr⟩ := ZF.exists_setRelationOn_of_denote Z J ψ η Q
  exact ⟨Q,S,⟨cond,fun p q=>(sr p q).trans (and_congr_right fun _=>and_congr_right fun _=>sat' p q)⟩⟩

include CW in
theorem vp_outer_product_order {ω A T U Q S:W.Domain}
    (prod:VpOuterProduct CW ω T Q S) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (hw:W.IsOmega ω) : Cond_order_d W Q S Q := by
  have reader {i D B L b F R Γ} (iw:W.mem i ω)
      (d:VpLevyDecode T i D B L b F R Γ) : Cond_order_d W B L B := by
    obtain ⟨κ,D',B',L',b',F',R',Γ',ik,d',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows iw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 d d'
    exact O
  refine ⟨?_,?_,fun p hp h=>(KP.mem_irrefl_d K Q ((prod.order p Q).mp h).2.1).elim⟩
  · intro p hp
    obtain ⟨n,nw,fn,dom,row⟩ := (prod.conditions p).mp hp
    refine (prod.order p p).mpr ⟨hp,hp,fun i x ix=>?_⟩
    obtain ⟨D,B,L,b,F,R,Γ,d,xB⟩ := row i x ix
    have iw := hw.transitive K n nw i ((dom i).mpr ⟨x,ix⟩)
    exact ⟨x,D,B,L,b,F,R,Γ,ix,d,(reader iw d).refl x xB⟩
  · intro p q r hp hq hr pq qr
    obtain ⟨n,nw,fn,dom,row⟩ := (prod.conditions r).mp hr
    refine (prod.order p r).mpr ⟨hp,hr,fun i x ix=>?_⟩
    obtain ⟨y,D,B,L,b,F,R,Γ,iy,d,yx⟩ := ((prod.order q r).mp qr).2.2 i x ix
    obtain ⟨z,D',B',L',b',F',R',Γ',iz,d',zy⟩ := ((prod.order p q).mp pq).2.2 i y iy
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 d d'
    have iw := hw.transitive K n nw i ((dom i).mpr ⟨x,ix⟩)
    obtain ⟨κ,D',B',L',b',F',R',Γ',ik,dd,hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows iw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 d dd
    exact ⟨z,D,B,L,b,F,R,Γ,iz,d,O.trans z y x ((block.order z y).mp zy).1
      ((block.order z y).mp zy).2.1 ((block.order y x).mp yx).2.1 zy yx⟩

#print axioms vp_outer_product_exists
#print axioms vp_outer_product_order
end UltimateL.HODSeat.RelativeDegree.Vopenka
