import UBDerivedLevyProductDense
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
theorem vp_outer_graph_source {T p q i x D B L b F R Γ:W.Domain}
    (tf:W.IsSetFunction J T) (pf:W.IsSetFunction J p)
    (graph:VpOuterGraph T p q) (dec:VpLevyDecode T i D B L b F R Γ)
    (ix:Entry_d W i x p) : ∃ y,Entry_d W i y q∧Entry_d W x y Γ := by
  obtain ⟨y,iy⟩ := (graph.1 i).mp ⟨x,ix⟩
  obtain ⟨u,D',B',L',b',F',R',Γ',iu,dec',uy⟩ := graph.2 i y iy
  obtain rfl := pf.2 i x u ix iu
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf dec dec'
  exact ⟨y,iy,uy⟩

include CW in
theorem vp_outer_graph_mono {ω A T U P R Q S p q x y:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (out:VpOuterProduct CW ω T Q S)
    (xp:VpOuterGraph T p x) (yq:VpOuterGraph T q y)
    (xQ:W.mem x Q) (yQ:W.mem y Q) (pq:Entry_d W p q R) :
    Entry_d W x y S := by
  obtain ⟨np,npw,pa⟩ := (prod.conditions p).mp ((prod.order p q).mp pq).1
  obtain ⟨nq,nqw,qa⟩ := (prod.conditions q).mp ((prod.order p q).mp pq).2.1
  refine (out.order x y).mpr ⟨xQ,yQ,fun i v iv=>?_⟩
  obtain ⟨u,D,B,L,b,F,R',Γ,iu,dec,uv⟩ := yq.2 i v iv
  obtain ⟨s,is,su⟩ := ((prod.order p q).mp pq).2.2 i u iu
  obtain ⟨t,it,st⟩ := vp_outer_graph_source CW tf.1 pa.function xp dec is
  obtain ⟨κ,D',B',L',b',F',R'',Γ',ik,dec',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
    vp_levy_decode_at CW tf rows (hw.transitive K nq nqw i ((qa.domain i).mpr ⟨u,iu⟩))
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  exact ⟨t,D,B,L,b,F,R',Γ,it,dec,map.mono s u t v st uv ((ord s u).mpr
    ⟨(map.domain s t st).1.1,(map.domain u v uv).1.1,su⟩)⟩

set_predicate VpCoordCommon / vp_coord_common_m (T p q i x) in W :=
  ⟪∃ D B L b F R Γ,VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧x∈F∧
    (∀ s,entry_sat_l(i,s,p)→entry_sat_l(x,s,R))∧
    (∀ s,entry_sat_l(i,s,q)→entry_sat_l(x,s,R))⟫

include CW in
theorem vp_outer_graph_compat {ω A T U P R Q S p q x y:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (prod:Fp_product_d Z ω A P R) (out:VpOuterProduct CW ω T Q S)
    (xp:VpOuterGraph T p x) (yq:VpOuterGraph T q y)
    (pP:W.mem p P) (qP:W.mem q P)
    (cmp:Cmp_d W Q S Q x y) : Cmp_d W P R P p q := by
  obtain ⟨r,rr,ry⟩ := cmp
  obtain ⟨n,nw,rf,rd,rc⟩ := (out.conditions r).mp rr.1
  obtain ⟨np,npw,pa⟩ := (prod.conditions p).mp pP
  obtain ⟨nq,nqw,qa⟩ := (prod.conditions q).mp qP
  obtain ⟨nx,nxw,xf,xd,xc⟩ := (out.conditions x).mp ((out.order r x).mp rr.2.2).2.1
  obtain ⟨ny,nyw,yf,yd,yc⟩ := (out.conditions y).mp ((out.order r y).mp ry).2.1
  have row_le {i u z D B L b F R' Γ} (iu:Entry_d W i u x) (iz:Entry_d W i z r)
      (dec:VpLevyDecode T i D B L b F R' Γ) : Entry_d W z u L := by
    obtain ⟨z',D',B',L',b',F',R'',Γ',iz',dec',zu⟩ := ((out.order r x).mp rr.2.2).2.2 i u iu
    obtain rfl := rf.2 i z z' iz iz'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    exact zu
  have row_le' {i u z D B L b F R' Γ} (iu:Entry_d W i u y) (iz:Entry_d W i z r)
      (dec:VpLevyDecode T i D B L b F R' Γ) : Entry_d W z u L := by
    obtain ⟨z',D',B',L',b',F',R'',Γ',iz',dec',zu⟩ := ((out.order r y).mp ry).2.2 i u iu
    obtain rfl := rf.2 i z z' iz iz'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
    exact zu
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z T
  let ρ : Env W 3 := ⟨fun i=>[T,p,q].get i,fun _=>q⟩
  let φ : BinarySchema 3 := {code:=closedₛ vp_coord_common_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have sat i c : φ.denote ρ i c↔VpCoordCommon T p q i c := by
    simp only [φ,schema_eval]; exact vp_coord_common_sat_l Z.1 _ _ _ _ _ _
  obtain ⟨s,sf,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=n) (Y:=V) (fun i iN=>by
    obtain ⟨z,iz⟩ := (rd i).mp iN
    obtain ⟨κ,D,B,L,b,F,R',Γ,ik,dec,hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    have getp u (iu:Entry_d W i u p) := vp_outer_graph_source CW tf.1 pa.function xp dec iu
    have getq u (iu:Entry_d W i u q) := vp_outer_graph_source CW tf.1 qa.function yq dec iu
    have choice : ∃ c,W.mem c F∧(∀ u,Entry_d W i u p→Entry_d W c u R')∧
        ∀ v,Entry_d W i v q→Entry_d W c v R' := by
      by_cases hp:∃ u,Entry_d W i u p
      · obtain ⟨u,iu⟩ := hp
        obtain ⟨a,ia,ua⟩ := getp u iu
        by_cases hq:∃ v,Entry_d W i v q
        · obtain ⟨v,iv⟩ := hq
          obtain ⟨d,id,vd⟩ := getq v iv
          have za := row_le ia iz dec
          have zd := row_le' id iz dec
          have zB := ((block.order z a).mp za).1
          obtain ⟨c,cr,cv⟩ := map.compat u v a d ua vd
            ⟨z,⟨zB,fun e=>KP.mem_irrefl_d K B (e ▸ zB),za⟩,zd⟩
          exact ⟨c,cr.1,fun w iw=>(pa.function.2 i u w iu iw) ▸ cr.2.2,
            fun w iw=>(qa.function.2 i v w iv iw) ▸ cv⟩
        · have uF := (map.domain u a ua).1.1
          exact ⟨u,uF,fun w iw=>(pa.function.2 i u w iu iw) ▸ OF.refl u uF,
            fun w iw=>(hq ⟨w,iw⟩).elim⟩
      · by_cases hq:∃ v,Entry_d W i v q
        · obtain ⟨v,iv⟩ := hq
          obtain ⟨d,id,vd⟩ := getq v iv
          have vF := (map.domain v d vd).1.1
          exact ⟨v,vF,fun w iw=>(hp ⟨w,iw⟩).elim,
            fun w iw=>(qa.function.2 i v w iv iw) ▸ OF.refl v vF⟩
        · obtain ⟨o,oe,ow⟩ := hw.1.1
          exact ⟨o,(fs o).mpr ⟨o,ow,ds_empty_fun_l J oe⟩,
            fun w iw=>(hp ⟨w,iw⟩).elim,fun w iw=>(hq ⟨w,iw⟩).elim⟩
    obtain ⟨c,cF,cp,cq⟩ := choice
    exact ⟨c,tc.1 F (vp_levy_decode_bound CW tc dec).2 c cF,
      (sat i c).mpr ⟨D,B,L,b,F,R',Γ,dec,cF,cp,cq⟩⟩)
  have has i c (ic:Entry_d W i c s) :
      ∃ D B L b F R Γ,VpLevyDecode T i D B L b F R Γ∧W.mem c F := by
    obtain ⟨D,B,L,b,F,R',Γ,dec,cF,cp,cq⟩ := (sat i c).mp (read i c ic)
    exact ⟨D,B,L,b,F,R',Γ,dec,cF⟩
  have sP := vp_product_from_rows CW hw nw tf rows prod sf has
  have slep : Fp_le_d J s p := by
    intro i u iu
    obtain ⟨a,ia⟩ := (xp.1 i).mp ⟨u,iu⟩
    obtain ⟨z,D,B,L,b,F,R',Γ,iz,dec,za⟩ := ((out.order r x).mp rr.2.2).2.2 i a ia
    have iN := (rd i).mpr ⟨z,iz⟩
    obtain ⟨c,ic⟩ := (sf.2.1 i).mp iN
    obtain ⟨D',B',L',b',F',R'',Γ',dec',cF,cp,cq⟩ := (sat i c).mp (read i c ic)
    obtain ⟨κ,D'',B'',L'',b'',F'',R''',Γ'',ik,d'',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec' d''
    exact ⟨c,ic,((ord c u).mp (cp u iu)).2.2⟩
  have sleq : Fp_le_d J s q := by
    intro i u iu
    obtain ⟨a,ia⟩ := (yq.1 i).mp ⟨u,iu⟩
    obtain ⟨z,D,B,L,b,F,R',Γ,iz,dec,za⟩ := ((out.order r y).mp ry).2.2 i a ia
    have iN := (rd i).mpr ⟨z,iz⟩
    obtain ⟨c,ic⟩ := (sf.2.1 i).mp iN
    obtain ⟨D',B',L',b',F',R'',Γ',dec',cF,cp,cq⟩ := (sat i c).mp (read i c ic)
    obtain ⟨κ,D'',B'',L'',b'',F'',R''',Γ'',ik,d'',hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec' d''
    exact ⟨c,ic,((ord c u).mp (cq u iu)).2.2⟩
  exact ⟨s,⟨sP,fun e=>KP.mem_irrefl_d K P (e ▸ sP),(prod.order s p).mpr ⟨sP,pP,slep⟩⟩,
    (prod.order s q).mpr ⟨sP,qP,sleq⟩⟩

#print axioms vp_outer_graph_mono
#print axioms vp_outer_graph_compat
end UltimateL.HODSeat.RelativeDegree.Vopenka
