import UBDerivedLevyProductCompat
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

include CW in
theorem vp_outer_full_map {ω A T U P R Q S:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunction J A)
    (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (out:VpOuterProduct CW ω T Q S) :
    ∃ G,Dmap_d P R P Q S Q G∧
      ∀ p q,Entry_d W p q G↔W.mem p P∧W.mem q Q∧VpOuterGraph T p q := by
  have maps i D B L b F R' Γ (dec:VpLevyDecode T i D B L b F R' Γ) :
      ∀ x y z,Entry_d W x y Γ→Entry_d W x z Γ→y=z := by
    have iw : W.mem i ω := by
      obtain ⟨t,a₁,a₂,a₃,a₄,a₅,it,p₀,p₁,p₂,p₃,p₄,p₅⟩ := dec
      exact tf.input_mem_of_pairMember it
    obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows iw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    exact map.functional
  let ρ : Env W 2 := ⟨fun i=>[T,Q].get i,fun _=>Q⟩
  let φ : BinarySchema 2 := {code:=closedₛ .conj (.mem .newest (.bound 3)) (vp_outer_graph_m (.bound 2) (.bound 1) .newest)}
  have sat p q : φ.denote ρ p q↔W.mem q Q∧VpOuterGraph T p q := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_outer_graph_sat_l Z.1]
    rfl
  obtain ⟨G,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=P) (target:=Q)
    (fun p hp=>by
      obtain ⟨q,qQ,h⟩ := vp_outer_graph_total CW hw af tf rows prod out hp
      exact ⟨q,(sat p q).mpr ⟨qQ,h⟩⟩)
    (fun p hp q r hq hr=>by
      obtain ⟨qQ,hq⟩ := (sat p q).mp hq
      obtain ⟨rQ,hr⟩ := (sat p r).mp hr
      obtain ⟨n,nw,pa⟩ := (prod.conditions p).mp hp
      obtain ⟨m,mw,qf,qd,qc⟩ := (out.conditions q).mp qQ
      obtain ⟨l,lw,rf,rd,rc⟩ := (out.conditions r).mp rQ
      exact vp_outer_graph_unique CW tf.1 pa.function qf rf hq hr maps)
    (fun p q hp hq=>((sat p q).mp hq).1)
  have spec p q := (read p q).trans (and_congr_right fun _=>sat p q)
  refine ⟨G,⟨fun p hp _=>(gf.2.2 p hp).imp fun _ h=>h.2,?_,gf.1.2,?_,?_,?_⟩,spec⟩
  · intro p q pq
    obtain ⟨pP,qQ,h⟩ := (spec p q).mp pq
    exact ⟨⟨pP,fun e=>KP.mem_irrefl_d K P (e ▸ pP)⟩,qQ,fun e=>KP.mem_irrefl_d K Q (e ▸ qQ)⟩
  · intro p q x y px qy pq
    obtain ⟨pP,xQ,h⟩ := (spec p x).mp px
    obtain ⟨qP,yQ,k⟩ := (spec q y).mp qy
    exact vp_outer_graph_mono CW hw tf rows prod out h k xQ yQ pq
  · intro p q x y px qy cmp
    obtain ⟨pP,xQ,h⟩ := (spec p x).mp px
    obtain ⟨qP,yQ,k⟩ := (spec q y).mp qy
    exact vp_outer_graph_compat CW hw tf rows prod out h k pP qP cmp
  · intro q qQ _
    obtain ⟨p,pP,below⟩ := vp_outer_graph_dense CW hw tf rows prod out qQ
    obtain ⟨x,xQ,px⟩ := gf.2.2 p pP
    exact ⟨p,x,px,below x xQ ((spec p x).mp px).2.2⟩

include CW in
theorem vp_outer_product_top {ω T Q S:W.Domain}
    (hw:W.IsOmega ω) (out:VpOuterProduct CW ω T Q S) :
    ∃ a,W.mem a Q∧∀ q,W.mem q Q→Entry_d W q a S := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have oQ := (out.conditions o).mpr ⟨o,ow,(ds_empty_fun_l J (X:=o) oe).1,(ds_empty_fun_l J (X:=o) oe).2.1,
    fun i x ix=>by obtain ⟨a,pa,ao⟩ := ix; exact (oe a ao).elim⟩
  exact ⟨o,oQ,fun q qQ=>(out.order q o).mpr ⟨qQ,oQ,fun i x ix=>by
    obtain ⟨a,pa,ao⟩ := ix; exact (oe a ao).elim⟩⟩

include CW in
theorem vp_levy_outer_system {ω A A₀ P R:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (prod:Fp_product_d Z ω A P R) :
    ∃ T U Q S G a,W.IsSetFunctionFromTo J T ω U∧
      (∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)∧VpOuterProduct CW ω T Q S∧
      W.mem a Q∧(∀ q,W.mem q Q→Entry_d W q a S)∧Cond_order_d W Q S Q∧
      Dmap_d P R P Q S Q G∧
      ∀ p q,Entry_d W p q G↔W.mem p P∧W.mem q Q∧VpOuterGraph T p q := by
  obtain ⟨T,U,tf,rows⟩ := vp_levy_table CW hw af big inc
  obtain ⟨Q,S,out⟩ := vp_outer_product_exists CW (T:=T) hw
  obtain ⟨G,map,spec⟩ := vp_outer_full_map CW hw af.1 tf rows prod out
  obtain ⟨a,aQ,top⟩ := vp_outer_product_top CW hw out
  exact ⟨T,U,Q,S,G,a,tf,rows,out,aQ,top,vp_outer_product_order CW out tf rows hw,map,spec⟩

#print axioms vp_outer_full_map
#print axioms vp_levy_outer_system
end UltimateL.HODSeat.RelativeDegree.Vopenka
