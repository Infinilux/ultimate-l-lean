import UBDerivedLevyNativeFullMap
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

set_predicate VpDmapComp / vp_dmap_comp_m (F G p q) in W :=
  ⟪∃ x,entry_sat_l(p,x,F)∧entry_sat_l(x,q,G)⟫

include CW in
theorem vp_dmap_comp {P R Q S B L F G:W.Domain}
    (m:Dmap_d P R P Q S Q F) (n:Dmap_d Q S Q B L B G) (O:Cond_order_d W B L B) :
    ∃ H,Dmap_d P R P B L B H∧
      ∀ p b,Entry_d W p b H↔∃ q,Entry_d W p q F∧Entry_d W q b G := by
  let ρ : Env W 2 := ⟨fun i=>[F,G].get i,fun _=>G⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_dmap_comp_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat p b : φ.denote ρ p b↔VpDmapComp F G p b := by
    simp only [φ,schema_eval]; exact vp_dmap_comp_sat_l Z.1 _ _ _ _ _
  obtain ⟨H,hf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=P) (target:=B)
    (fun p pP=>by
      obtain ⟨q,pq⟩ := m.total p pP (fun e=>KP.mem_irrefl_d K P (e ▸ pP))
      obtain ⟨b,qb⟩ := n.total q (m.domain p q pq).2.1 (m.domain p q pq).2.2
      exact ⟨b,(sat p b).mpr ⟨q,pq,qb⟩⟩)
    (fun p _ b c hb hc=>by
      obtain ⟨q,pq,qb⟩ := (sat p b).mp hb
      obtain ⟨r,pr,rc⟩ := (sat p c).mp hc
      obtain rfl := m.functional p q r pq pr
      exact n.functional q b c qb rc)
    (fun p b _ h=>by obtain ⟨q,pq,qb⟩ := (sat p b).mp h; exact (n.domain q b qb).2.1)
  have spec p b : Entry_d W p b H↔∃ q,Entry_d W p q F∧Entry_d W q b G := by
    refine (read p b).trans ⟨fun h=>(sat p b).mp h.2,fun ⟨q,pq,qb⟩=>⟨(m.domain p q pq).1.1,(sat p b).mpr ⟨q,pq,qb⟩⟩⟩
  refine ⟨H,⟨fun p hp _=>(hf.2.2 p hp).imp fun _ h=>h.2,?_,hf.1.2,?_,?_,?_⟩,spec⟩
  · intro p b pb
    obtain ⟨q,pq,qb⟩ := (spec p b).mp pb
    exact ⟨(m.domain p q pq).1,(n.domain q b qb).2⟩
  · intro p q x y px qy pq
    obtain ⟨a,pa,ax⟩ := (spec p x).mp px
    obtain ⟨b,qb,by₀⟩ := (spec q y).mp qy
    exact n.mono a b x y ax by₀ (m.mono p q a b pa qb pq)
  · intro p q x y px qy cmp
    obtain ⟨a,pa,ax⟩ := (spec p x).mp px
    obtain ⟨b,qb,by₀⟩ := (spec q y).mp qy
    exact m.compat p q a b pa qb (n.compat a b x y ax by₀ cmp)
  · intro b bB bn
    obtain ⟨q,c,qc,cb⟩ := n.dense b bB bn
    obtain ⟨p,r,pr,rq⟩ := m.dense q (n.domain q c qc).1.1 (n.domain q c qc).1.2
    obtain ⟨v,rv⟩ := n.total r (m.domain p r pr).2.1 (m.domain p r pr).2.2
    -- Target order transitivity is needed for a dense composition.
    exact ⟨p,v,(spec p v).mpr ⟨r,pr,rv⟩,O.trans v c b (n.domain r v rv).2.1 (n.domain q c qc).2.1 bB (n.mono r q v c rv qc rq) cb⟩

structure VpStandardComparison (ω A P R lam T U Q S B L X P' R' G F E H:W.Domain) : Prop where
  ordinal : W.IsOrdinal lam
  supremum : ∀ ξ,W.mem ξ lam↔∃ i κ,W.mem i ω∧Entry_d W i κ A∧W.mem ξ κ
  cover : ∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ
  partition : ∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j
  table : W.IsSetFunctionFromTo J T ω U
  rows : ∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t
  outer : VpOuterProduct CW ω T Q S
  flat : VpFlatLevy CW ω lam B L
  native : Levy Z ω lam X P' R'
  graph1 : Dmap_d P R P Q S Q G
  graph2 : Dmap_d Q S Q B L B F
  graph3 : Dmap_d B L B P' R' P' E
  fullMap : Dmap_d P R P P' R' P' H
  read1 : ∀ p q,Entry_d W p q G↔W.mem p P∧W.mem q Q∧VpOuterGraph T p q
  read2 : ∀ p q,Entry_d W p q F↔W.mem p Q∧W.mem q B∧VpFlatten p q
  read3 : ∀ p q,Entry_d W p q E↔W.mem p B∧W.mem q P'∧VpNativeRead p q
  read : ∀ p q,Entry_d W p q H↔∃ x y,Entry_d W p x G∧Entry_d W x y F∧Entry_d W y q E

include CW in
theorem vp_standard_levy {ω A A₀ P R:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (prod:Fp_product_d Z ω A P R) :
    ∃ lam T U Q S B L X P' R' G F E H,VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H := by
  obtain ⟨T,U,Q,S,G,a,tf,rows,out,aQ,top,QS,map1,read1⟩ := vp_levy_outer_system CW hw af big inc prod
  obtain ⟨lam,ol,sup,cover,part⟩ := vp_levy_partition CW hw af (fun i κ ik=>(big i κ ik).1.1) inc tf rows
  obtain ⟨B,L,flat⟩ := vp_flat_exists CW hw ol
  obtain ⟨F,map2,read2⟩ := vp_flatten_full_map CW hw tf rows cover part out flat
  obtain ⟨X,P',R',native⟩ := levy_exists Z ω lam
  obtain ⟨E,map3,read3⟩ := vp_native_full_map CW hw ol flat native
  obtain ⟨I,mapI,readI⟩ := vp_dmap_comp CW map1 map2 (vp_flat_order CW flat)
  obtain ⟨H,mapH,readH⟩ := vp_dmap_comp CW mapI map3 (Levy.poset Z native)
  have read p q : Entry_d W p q H↔∃ x y,Entry_d W p x G∧Entry_d W x y F∧Entry_d W y q E := by
    refine (readH p q).trans ⟨fun ⟨y,py,yq⟩=>by
      obtain ⟨x,px,xy⟩ := (readI p y).mp py
      exact ⟨x,y,px,xy,yq⟩,fun ⟨x,y,px,xy,yq⟩=>⟨y,(readI p y).mpr ⟨x,px,xy⟩,yq⟩⟩
  exact ⟨lam,T,U,Q,S,B,L,X,P',R',G,F,E,H,⟨ol,sup,cover,part,tf,rows,out,flat,native,
    map1,map2,map3,mapH,read1,read2,read3,read⟩⟩

#print axioms vp_dmap_comp
#print axioms vp_standard_levy
end UltimateL.HODSeat.RelativeDegree.Vopenka
