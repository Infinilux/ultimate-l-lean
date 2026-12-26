import UBDerivedLevyProductMap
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

set_predicate VpCoordLift / vp_coord_lift_m (T q i x) in W :=
  ⟪∃ D B L b F R Γ y z,VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧
    entry_sat_l(i,y,q)∧entry_sat_l(x,z,Γ)∧entry_sat_l(z,y,L)⟫

include CW in
theorem vp_product_from_rows {ω A T U P R n p V:W.Domain}
    (hw:W.IsOmega ω) (nw:W.mem n ω)
    (tf:W.IsSetFunctionFromTo J T ω U) (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (pf:W.IsSetFunctionFromTo J p n V)
    (has:∀ i x,Entry_d W i x p→∃ D B L b F R Γ,VpLevyDecode T i D B L b F R Γ∧W.mem x F) :
    W.mem p P := by
  refine (prod.conditions p).mpr ⟨n,nw,pf.1,pf.2.1,fun i x ix=>?_⟩
  obtain ⟨D,B,L,b,F,R',Γ,dec,xF⟩ := has i x ix
  obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
    vp_levy_decode_at CW tf rows (hw.transitive K n nw i (pf.input_mem_of_pairMember ix))
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  obtain ⟨m,mw,fx⟩ := (fs x).mp xF
  exact ⟨κ,m,ik,mw,fx⟩

include CW in
theorem vp_outer_graph_dense {ω A T U P R Q S q:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (out:VpOuterProduct CW ω T Q S)
    (hq:W.mem q Q) :
    ∃ p,W.mem p P∧∀ v,W.mem v Q→VpOuterGraph T p v→Entry_d W v q S := by
  obtain ⟨n,nw,qf,dom,qr⟩ := (out.conditions q).mp hq
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z T
  let ρ : Env W 2 := ⟨fun i=>[T,q].get i,fun _=>q⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_coord_lift_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i x : φ.denote ρ i x↔VpCoordLift T q i x := by
    simp only [φ,schema_eval]; exact vp_coord_lift_sat_l Z.1 _ _ _ _ _
  obtain ⟨p,pf,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=n) (Y:=V) (fun i iN=>by
    obtain ⟨y,iy⟩ := (dom i).mp iN
    obtain ⟨D,B,L,b,F,R',Γ,dec,yB⟩ := qr i y iy
    obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    obtain ⟨x,z,xz,zy⟩ := map.dense y yB (fun e=>KP.mem_irrefl_d K B (e ▸ yB))
    exact ⟨x,tc.1 F (vp_levy_decode_bound CW tc dec).2 x (map.domain x z xz).1.1,
      (sat i x).mpr ⟨D,B,L,b,F,R',Γ,y,z,dec,iy,xz,zy⟩⟩)
  have has i x (ix:Entry_d W i x p) :
      ∃ D B L b F R Γ,VpLevyDecode T i D B L b F R Γ∧W.mem x F := by
    obtain ⟨D,B,L,b,F,R',Γ,y,z,dec,iy,xz,zy⟩ := (sat i x).mp (read i x ix)
    obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i (pf.input_mem_of_pairMember ix))
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    exact ⟨D,B,L,b,F,R',Γ,dec,(map.domain x z xz).1.1⟩
  have pP := vp_product_from_rows CW hw nw tf rows prod pf has
  refine ⟨p,pP,fun v vQ graph=>(out.order v q).mpr ⟨vQ,hq,fun i y iy=>?_⟩⟩
  have iN := (dom i).mpr ⟨y,iy⟩
  obtain ⟨x,ix⟩ := (pf.2.1 i).mp iN
  obtain ⟨D,B,L,b,F,R',Γ,y',z,dec,iy',xz,zy⟩ := (sat i x).mp (read i x ix)
  obtain rfl := qf.2 i y y' iy iy'
  obtain ⟨t,it⟩ := (graph.1 i).mp ⟨x,ix⟩
  obtain ⟨u,D',B',L',b',F',R'',Γ',iu,dec',ut⟩ := graph.2 i t it
  obtain rfl := pf.1.2 i x u ix iu
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
    vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  exact ⟨t,D,B,L,b,F,R',Γ,it,dec,(map.functional x z t xz ut) ▸ zy⟩

#print axioms vp_outer_graph_dense
end UltimateL.HODSeat.RelativeDegree.Vopenka
