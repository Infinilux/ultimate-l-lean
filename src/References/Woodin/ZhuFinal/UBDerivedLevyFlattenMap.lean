import UBDerivedLevyFlat
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_outer_row_read {ω A T U Q S p i t:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (out:VpOuterProduct CW ω T Q S) (pQ:W.mem p Q) (it:Entry_d W i t p) :
    ∃ κ D B L b F R Γ,W.mem i ω∧Entry_d W i κ A∧VpLevyDecode T i D B L b F R Γ∧
      VpLevyBlock Z ω D κ B L∧W.mem t B := by
  obtain ⟨n,nw,pf,pd,row⟩ := (out.conditions p).mp pQ
  have iw := hw.transitive K n nw i ((pd i).mpr ⟨t,it⟩)
  obtain ⟨D,B,L,b,F,R,Γ,dec,tB⟩ := row i t it
  obtain ⟨κ,D',B',L',b',F',R',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
    vp_levy_decode_at CW tf rows iw
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  exact ⟨κ,D,B,L,b,F,R,Γ,iw,ik,dec,block,tB⟩

include CW in
theorem vp_flatten_total {ω A T U Q S lam P R p:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (cover:∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ)
    (part:∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j)
    (out:VpOuterProduct CW ω T Q S) (flat:VpFlatLevy CW ω lam P R) (pQ:W.mem p Q) :
    ∃ q,W.mem q P∧VpFlatten p q := by
  obtain ⟨n,nw,pf,pd,pr⟩ := (out.conditions p).mp pQ
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z J pf pd
  have f : W.IsSetFunctionFromTo J p n V := ⟨pf,pd,fun i iN=>by
    obtain ⟨t,it⟩ := (pd i).mp iN
    exact ⟨t,(vr t).mpr ⟨i,it⟩,it⟩⟩
  have vf := ZF.finite_image_l J Z hw ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩ f
    (fun t tv=>by obtain ⟨i,it⟩ := (vr t).mp tv; exact ⟨i,(pd i).mpr ⟨t,it⟩,it⟩)
  obtain ⟨q,un⟩ := KP.exists_union K V
  have flatten : VpFlatten p q := fun a=>(un a).trans ⟨fun ⟨t,tV,aT⟩=>by
    obtain ⟨i,it⟩ := (vr t).mp tV
    exact ⟨i,t,it,aT⟩,fun ⟨i,t,it,aT⟩=>⟨t,(vr t).mpr ⟨i,it⟩,aT⟩⟩
  have fin := vp_finite_family_union CW hw vf (fun t tv=>by
    obtain ⟨i,it⟩ := (vr t).mp tv
    obtain ⟨κ,D,B,L,b,F,R',Γ,iw,ik,dec,block,tB⟩ := vp_outer_row_read CW hw tf rows out pQ it
    exact ((block.members t).mp tB).2.1) un
  have typed {ξ s} (h:Entry_d W ξ s q) : ∃ i t,W.mem i ω∧Entry_d W i t p∧Entry_d W ξ s t∧
      VpLevyIndex T i ξ∧(∃ m,W.mem m ω∧W.IsSetFunctionFromTo J s m ξ) := by
    obtain ⟨i,t,it,ξs⟩ := (vp_flatten_entry CW flatten).mp h
    obtain ⟨κ,D,B,L,b,F,R',Γ,iw,ik,dec,block,tB⟩ := vp_outer_row_read CW hw tf rows out pQ it
    obtain ⟨ξD,m,mw,fs⟩ := ((block.members t).mp tB).2.2.2 ξ s ξs
    exact ⟨i,t,iw,it,ξs,⟨D,B,L,b,F,R',Γ,dec,ξD⟩,m,mw,fs⟩
  have qf : W.IsSetFunction J q := ⟨fun a aq=>by
    obtain ⟨i,t,it,aT⟩ := (flatten a).mp aq
    obtain ⟨κ,D,B,L,b,F,R',Γ,iw,ik,dec,block,tB⟩ := vp_outer_row_read CW hw tf rows out pQ it
    exact ((block.members t).mp tB).1.1 a aT,
    fun ξ s v ξs ξv=>by
      obtain ⟨i,t,iw,it,st,idx,_⟩ := typed ξs
      obtain ⟨j,u,jw,ju,uv,idx',_⟩ := typed ξv
      obtain rfl := part ξ i j iw jw idx idx'
      obtain rfl := pf.2 i t u it ju
      obtain ⟨κ,D,B,L,b,F,R',Γ,_,ik,dec,block,tB⟩ := vp_outer_row_read CW hw tf rows out pQ it
      exact ((block.members t).mp tB).1.2 ξ s v st uv⟩
  exact ⟨q,(flat.members q).mpr ⟨qf,fin,fun ξ s ξs=>by
    obtain ⟨i,t,iw,it,st,idx,h⟩ := typed ξs
    exact ⟨(cover ξ).mpr ⟨i,iw,idx⟩,h⟩⟩,flatten⟩

include CW in
theorem vp_flatten_order {ω A T U Q S lam P R p q x y:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (part:∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j)
    (out:VpOuterProduct CW ω T Q S) (flat:VpFlatLevy CW ω lam P R)
    (pQ:W.mem p Q) (qQ:W.mem q Q) (xP:W.mem x P) (yP:W.mem y P)
    (xp:VpFlatten p x) (yq:VpFlatten q y) :
    Entry_d W x y R↔Entry_d W p q S := by
  constructor
  · intro xy
    obtain ⟨n,nw,pf,pd,pr⟩ := (out.conditions p).mp pQ
    refine (out.order p q).mpr ⟨pQ,qQ,fun i t it=>?_⟩
    obtain ⟨κ,D,B,L,b,F,R',Γ,iw,ik,dec,block,tB⟩ := vp_outer_row_read CW hw tf rows out qQ it
    obtain ⟨s,ks⟩ := ((block.members t).mp tB).2.2.1
    have ksY := (vp_flatten_entry CW yq).mpr ⟨i,t,it,ks⟩
    obtain ⟨v,kv,sv⟩ := ((flat.order x y).mp xy).2.2 κ s ksY
    obtain ⟨j,u,ju,ku⟩ := (vp_flatten_entry CW xp).mp kv
    obtain ⟨δ,D',B',L',b',F',R'',Γ',jw,jδ,dec',block',uB⟩ := vp_outer_row_read CW hw tf rows out pQ ju
    obtain rfl := part κ i j iw jw
      ⟨D,B,L,b,F,R',Γ,dec,(((block.members t).mp tB).2.2.2 κ s ks).1⟩
      ⟨D',B',L',b',F',R'',Γ',dec',(((block'.members u).mp uB).2.2.2 κ v ku).1⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    refine ⟨u,D,B,L,b,F,R',Γ,ju,dec,(block.order u t).mpr ⟨uB,tB,fun ξ a ξa=>?_⟩⟩
    obtain ⟨v,ξv,av⟩ := ((flat.order x y).mp xy).2.2 ξ a ((vp_flatten_entry CW yq).mpr ⟨i,t,it,ξa⟩)
    obtain ⟨j,u',ju',ξu⟩ := (vp_flatten_entry CW xp).mp ξv
    obtain ⟨δ,D',B',L',b',F',R'',Γ',jw,jδ,dec',block',uB'⟩ :=
      vp_outer_row_read CW hw tf rows out pQ ju'
    obtain rfl := part ξ i j iw jw
      ⟨D,B,L,b,F,R',Γ,dec,(((block.members t).mp tB).2.2.2 ξ a ξa).1⟩
      ⟨D',B',L',b',F',R'',Γ',dec',(((block'.members u').mp uB').2.2.2 ξ v ξu).1⟩
    obtain rfl := pf.2 i u u' ju ju'
    exact ⟨v,ξu,av⟩
  · intro pq
    refine (flat.order x y).mpr ⟨xP,yP,fun ξ s ξs=>?_⟩
    obtain ⟨i,t,it,st⟩ := (vp_flatten_entry CW yq).mp ξs
    obtain ⟨u,D,B,L,b,F,R',Γ,iu,dec,ut⟩ := ((out.order p q).mp pq).2.2 i t it
    obtain ⟨κ,D',B',L',b',F',R'',Γ',iw,ik,dec',block,tB⟩ :=
      vp_outer_row_read CW hw tf rows out qQ it
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    obtain ⟨v,uv,sv⟩ := ((block.order u t).mp ut).2.2 ξ s st
    exact ⟨v,(vp_flatten_entry CW xp).mpr ⟨i,u,iu,uv⟩,sv⟩

#print axioms vp_flatten_total
#print axioms vp_flatten_order
end UltimateL.HODSeat.RelativeDegree.Vopenka
