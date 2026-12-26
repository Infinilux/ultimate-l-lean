import UBDerivedLevyFlattenMap
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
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

set_predicate VpIndexOfPair / vp_index_of_pair_m (T a i) in W :=
  ⟪∃ ξ s,KPair_d(a,ξ,s)∧VpLevyIndex(T,i,ξ)⟫

include CW in
theorem vp_flat_index_bound {ω lam T q:W.Domain} (hw:W.IsOmega ω)
    (cond:VpFlatCond J ω lam q)
    (cover:∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ)
    (part:∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j)
    (typed:∀ ξ i,VpLevyIndex T i ξ→W.mem i ω) :
    ∃ n,W.mem n ω∧∀ ξ s i,Entry_d W ξ s q→VpLevyIndex T i ξ→W.mem i n := by
  let ρ : Env W 1 := ⟨fun _=>T,fun _=>T⟩
  let φ : BinarySchema 1 := {code:=closedₛ vp_index_of_pair_m (.bound 2) (.bound 1) .newest}
  have sat a i : φ.denote ρ a i↔VpIndexOfPair T a i := by
    simp only [φ,schema_eval]; exact vp_index_of_pair_sat_l Z.1 _ _ _ _
  let η : Env W 2 := ⟨fun i=>[q,T].get i,fun _=>q⟩
  let ψ : UnarySchema 2 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 2))
      (vp_index_of_pair_m (.bound 3) .newest (.bound 1)))}
  have sat' i : ψ.denote η i↔∃ a,W.mem a q∧VpIndexOfPair T a i := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_index_of_pair_sat_l Z.1]
    rfl
  obtain ⟨E,er⟩ := ZF.separation_exists_d Z ψ η ω
  have image i : W.mem i E↔∃ a,W.mem a q∧φ.denote ρ a i := by
    refine (er i).trans ⟨fun ⟨iw,h⟩=>by obtain ⟨a,aq,ha⟩ := (sat' i).mp h; exact ⟨a,aq,(sat a i).mpr ha⟩,
      fun ⟨a,aq,ha⟩=>?_⟩
    obtain ⟨ξ,s,pair,idx⟩ := (sat a i).mp ha
    exact ⟨typed ξ i idx,(sat' i).mpr ⟨a,aq,ξ,s,pair,idx⟩⟩
  have ef := ZF.finite_defined_image_l J Z hw cond.2.1 φ ρ
    (fun a aq=>by
      obtain ⟨ξ,s,pair⟩ := cond.1.1 a aq
      obtain ⟨i,iw,idx⟩ := (cover ξ).mp (cond.2.2 ξ s ⟨a,pair,aq⟩).1
      exact ⟨i,(sat a i).mpr ⟨ξ,s,pair,idx⟩⟩)
    (fun a _ i j hi hj=>by
      obtain ⟨ξ,s,pair,idx⟩ := (sat a i).mp hi
      obtain ⟨ξ',s',pair',idx'⟩ := (sat a j).mp hj
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pair pair'
      exact part ξ i j (typed ξ i idx) (typed ξ j idx') idx idx')
    image
  have sub : W.MemberSubset E ω := fun i iE=>((er i).mp iE).1
  have bounded : ∃ n,W.mem n ω∧W.MemberSubset E n := by
    by_cases h:∃ i,W.mem i E
    · obtain ⟨m,mE,mx⟩ := ZF.finite_max_l J Z hw (hw.isOrdinal K) ef sub h
      obtain ⟨n,suc,nw⟩ := hw.1.2 m (sub m mE)
      exact ⟨n,nw,fun i iE=>(suc i).mpr ((mx i iE).elim Or.inl (fun e=>.inr (e ▸ fun _=>Iff.rfl)))⟩
    · obtain ⟨o,oe,ow⟩ := hw.1.1
      exact ⟨o,ow,fun i iE=>(h ⟨i,iE⟩).elim⟩
  obtain ⟨n,nw,ne⟩ := bounded
  refine ⟨n,nw,fun ξ s i ξs idx=>ne i ((image i).mpr ?_)⟩
  obtain ⟨a,pair,aq⟩ := ξs
  exact ⟨a,aq,(sat a i).mpr ⟨ξ,s,pair,idx⟩⟩

include CW in
theorem vp_flat_extend_one {ω lam q D κ B L:W.Domain}
    (hw:W.IsOmega ω) (cond:VpFlatCond J ω lam q)
    (block:VpLevyBlock Z ω D κ B L) (κD:W.mem κ D) :
    ∃ t,W.mem t B∧∀ ξ s,W.mem ξ D→Entry_d W ξ s q→Entry_d W ξ s t := by
  obtain ⟨u,cut⟩ := ZF.exists_restriction Z J q D
  have uf : W.IsSetFunction J u := ⟨cut.1,fun i s t is it=>cond.1.2 i s t ((cut.2 i s).mp is).2 ((cut.2 i t).mp it).2⟩
  have usub : W.MemberSubset u q := fun a au=>by
    obtain ⟨i,s,pair⟩ := cut.1 a au
    obtain ⟨v,pv,vq⟩ := ((cut.2 i s).mp ⟨a,pair,au⟩).2
    exact (kpair_unique_l W Z.1 pair pv).symm ▸ vq
  have ufin := ZF.finite_subset_l J Z cond.2.1 usub
  have ur i s (is:Entry_d W i s u) : W.mem i D∧∃ m,W.mem m ω∧W.IsSetFunctionFromTo J s m i :=
    ⟨((cut.2 i s).mp is).1,(cond.2.2 i s ((cut.2 i s).mp is).2).2⟩
  by_cases h:∃ s,Entry_d W κ s u
  · exact ⟨u,(block.members u).mpr ⟨uf,ufin,h,ur⟩,fun i s iD is=>(cut.2 i s).mpr ⟨iD,is⟩⟩
  · obtain ⟨o,oe,ow⟩ := hw.1.1
    obtain ⟨a,pair⟩ := J.total κ o
    obtain ⟨t,tr⟩ := KP.exists_insert K u a
    have read i s : Entry_d W i s t↔Entry_d W i s u∨(i=κ∧s=o) := by
      constructor
      · rintro ⟨v,pv,vt⟩
        rcases (tr v).mp vt with vu|rfl
        · exact .inl ⟨v,pv,vu⟩
        · exact .inr (kpair_injective_l W pv pair)
      · rintro (⟨v,pv,vu⟩|⟨rfl,rfl⟩)
        · exact ⟨v,pv,(tr v).mpr (.inl vu)⟩
        · exact ⟨a,pair,(tr a).mpr (.inr rfl)⟩
    have ft : W.IsSetFunction J t := ⟨fun v vt=>by
      rcases (tr v).mp vt with vu|rfl
      · exact uf.1 v vu
      · exact ⟨κ,o,pair⟩,
      fun i s v is iv=>by
        rcases (read i s).mp is with iu|⟨ie,se⟩
        · rcases (read i v).mp iv with iv|⟨ie,ve⟩
          · exact uf.2 i s v iu iv
          · exact (h ⟨s,ie ▸ iu⟩).elim
        · rcases (read i v).mp iv with iv|⟨ie',ve⟩
          · exact (h ⟨v,ie ▸ iv⟩).elim
          · exact se.trans ve.symm⟩
    exact ⟨t,(block.members t).mpr ⟨ft,ZF.finite_insert_l J Z hw ufin tr,⟨o,(read κ o).mpr (.inr ⟨rfl,rfl⟩)⟩,
      fun i s is=>((read i s).mp is).elim (ur i s) (fun ⟨ie,se⟩=>⟨ie.symm ▸ κD,o,ow,se.symm ▸ (ie.symm ▸ (ds_empty_fun_l J (X:=κ) oe))⟩)⟩,
      fun i s iD is=>(read i s).mpr (.inl ((cut.2 i s).mpr ⟨iD,is⟩))⟩

set_predicate VpCoordFromFlat / vp_coord_from_flat_m (T q i t) in W :=
  ⟪∃ D B L b F R Γ,VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧t∈B∧
    ∀ ξ s,ξ∈D→entry_sat_l(ξ,s,q)→entry_sat_l(ξ,s,t)⟫

include CW in
theorem vp_flatten_dense {ω A T U Q S lam P R q:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (cover:∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ)
    (part:∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j)
    (out:VpOuterProduct CW ω T Q S) (flat:VpFlatLevy CW ω lam P R)
    (qP:W.mem q P) :
    ∃ p,W.mem p Q∧∀ x,W.mem x P→VpFlatten p x→Entry_d W x q R := by
  have cond := (flat.members q).mp qP
  have typed ξ i (idx:VpLevyIndex T i ξ) : W.mem i ω := by
    obtain ⟨D,B,L,b,F,R',Γ,dec,ξD⟩ := idx
    obtain ⟨t,a₁,a₂,a₃,a₄,a₅,it,p₀,p₁,p₂,p₃,p₄,p₅⟩ := dec
    exact tf.input_mem_of_pairMember it
  obtain ⟨n,nw,bound⟩ := vp_flat_index_bound CW hw cond cover part typed
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z T
  let ρ : Env W 2 := ⟨fun i=>[T,q].get i,fun _=>q⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_coord_from_flat_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i t : φ.denote ρ i t↔VpCoordFromFlat T q i t := by
    simp only [φ,schema_eval]; exact vp_coord_from_flat_sat_l Z.1 _ _ _ _ _
  obtain ⟨p,pf,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=n) (Y:=V) (fun i iN=>by
    obtain ⟨κ,D,B,L,b,F,R',Γ,ik,dec,hD,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_decode_at CW tf rows (hw.transitive K n nw i iN)
    have κD : W.mem κ D := by
      obtain ⟨s,ks⟩ := ((block.members b).mp bB).2.2.1
      exact ((block.members b).mp bB).2.2.2 κ s ks |>.1
    obtain ⟨t,tB,keep⟩ := vp_flat_extend_one CW hw cond block κD
    exact ⟨t,tc.1 B (vp_levy_decode_bound CW tc dec).1 t tB,
      (sat i t).mpr ⟨D,B,L,b,F,R',Γ,dec,tB,keep⟩⟩)
  have pQ := (out.conditions p).mpr ⟨n,nw,pf.1,pf.2.1,fun i t it=>by
    obtain ⟨D,B,L,b,F,R',Γ,dec,tB,keep⟩ := (sat i t).mp (read i t it)
    exact ⟨D,B,L,b,F,R',Γ,dec,tB⟩⟩
  refine ⟨p,pQ,fun x xP graph=>(flat.order x q).mpr ⟨xP,qP,fun ξ s ξs=>?_⟩⟩
  obtain ⟨i,iw,D,B,L,b,F,R',Γ,dec,ξD⟩ := (cover ξ).mp (cond.2.2 ξ s ξs).1
  have iN := bound ξ s i ξs ⟨D,B,L,b,F,R',Γ,dec,ξD⟩
  obtain ⟨t,it⟩ := (pf.2.1 i).mp iN
  obtain ⟨D',B',L',b',F',R'',Γ',dec',tB,keep⟩ := (sat i t).mp (read i t it)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  exact ⟨s,(vp_flatten_entry CW graph).mpr ⟨i,t,it,keep ξ s ξD ξs⟩,fun _ h=>h⟩

#print axioms vp_flatten_dense
end UltimateL.HODSeat.RelativeDegree.Vopenka
