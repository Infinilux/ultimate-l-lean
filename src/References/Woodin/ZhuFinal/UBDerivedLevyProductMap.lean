import UBDerivedLevyProduct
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

set_predicate VpCoordMap / vp_coord_map_m (T p i y) in W :=
  ⟪∃ x D B L b F R Γ,entry_sat_l(i,x,p)∧VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧entry_sat_l(x,y,Γ)⟫

set_predicate VpOuterGraph / vp_outer_graph_m (T p q) in W :=
  ⟪(∀ i, (∃ x,entry_sat_l(i,x,p))↔(∃ y,entry_sat_l(i,y,q)))∧
    ∀ i y,entry_sat_l(i,y,q)→VpCoordMap(T,p,i,y)⟫

include CW in
theorem vp_outer_graph_unique {T p q r:W.Domain}
    (tf:W.IsSetFunction J T) (pf:W.IsSetFunction J p)
    (qf:W.IsSetFunction J q) (rf:W.IsSetFunction J r)
    (h:VpOuterGraph T p q) (h':VpOuterGraph T p r)
    (maps:∀ i D B L b F R Γ,VpLevyDecode T i D B L b F R Γ→
      ∀ x y z,Entry_d W x y Γ→Entry_d W x z Γ→y=z) : q=r := by
  have same i y (iy:Entry_d W i y q) : Entry_d W i y r := by
    obtain ⟨z,iz⟩ := (h'.1 i).mp ((h.1 i).mpr ⟨y,iy⟩)
    obtain ⟨x,D,B,L,b,F,R,Γ,ix,dec,xy⟩ := h.2 i y iy
    obtain ⟨x',D',B',L',b',F',R',Γ',ix',dec',xz⟩ := h'.2 i z iz
    obtain rfl := pf.2 i x x' ix ix'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf dec dec'
    exact (maps i D B L b F R Γ dec x y z xy xz) ▸ iz
  have same' i z (iz:Entry_d W i z r) : Entry_d W i z q := by
    obtain ⟨y,iy⟩ := (h.1 i).mp ((h'.1 i).mpr ⟨z,iz⟩)
    exact (rf.2 i y z (same i y iy) iz) ▸ iy
  exact Z.1.eq_of_same_members q r fun a=>⟨fun aq=>by
    obtain ⟨i,y,pa⟩ := qf.1 a aq
    obtain ⟨b,pb,br⟩ := same i y ⟨a,pa,aq⟩
    exact (kpair_unique_l W Z.1 pa pb).symm ▸ br,fun ar=>by
    obtain ⟨i,y,pa⟩ := rf.1 a ar
    obtain ⟨b,pb,bq⟩ := same' i y ⟨a,pa,ar⟩
    exact (kpair_unique_l W Z.1 pa pb).symm ▸ bq⟩

include CW in
theorem vp_outer_graph_total {ω A T U P R Q S p:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunction J A) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (out:VpOuterProduct CW ω T Q S)
    (hp:W.mem p P) :
    ∃ q,W.mem q Q∧VpOuterGraph T p q := by
  obtain ⟨n,nw,pa⟩ := (prod.conditions p).mp hp
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z T
  let ρ : Env W 2 := ⟨fun i=>[T,p].get i,fun _=>p⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_coord_map_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i y : φ.denote ρ i y↔VpCoordMap T p i y := by
    simp only [φ,schema_eval]; exact vp_coord_map_sat_l Z.1 _ _ _ _ _
  obtain ⟨q,qf,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=n) (Y:=V) (fun i iN=>by
    obtain ⟨x,ix⟩ := (pa.domain i).mp iN
    obtain ⟨κ,m,ik,mw,fx⟩ := pa.coordinates i x ix
    obtain ⟨κ',D,B,L,b,F,R',Γ,ik',dec,hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    have eq : κ=κ' := af.2 i κ κ' ik ik'
    have xF : W.mem x F := (fs x).mpr ⟨m,mw,eq ▸ fx⟩
    obtain ⟨y,xy⟩ := map.total x xF (fun e=>KP.mem_irrefl_d K F (e ▸ xF))
    exact ⟨y,tc.1 B (vp_levy_decode_bound CW tc dec).1 y (map.domain x y xy).2.1,
      (sat i y).mpr ⟨x,D,B,L,b,F,R',Γ,ix,dec,xy⟩⟩)
  have graph : VpOuterGraph T p q := ⟨fun i=>(pa.domain i).symm.trans (qf.2.1 i),
    fun i y iy=>(sat i y).mp (read i y iy)⟩
  have qa : VpOuterAt J T n q := ⟨qf.1,qf.2.1,fun i y iy=>by
    obtain ⟨x,D,B,L,b,F,R',Γ,ix,dec,xy⟩ := graph.2 i y iy
    obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i ((qf.2.1 i).mpr ⟨y,iy⟩))
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    exact ⟨D,B,L,b,F,R',Γ,dec,(map.domain x y xy).2.1⟩⟩
  exact ⟨q,(out.conditions q).mpr ⟨n,nw,qa⟩,graph⟩

end UltimateL.HODSeat.RelativeDegree.Vopenka
