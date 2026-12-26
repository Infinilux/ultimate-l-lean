import UBDerivedLevyNativeFill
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
theorem vp_fn_graph_finite {ω D X s:W.Domain} (hw:W.IsOmega ω) (df:Finite_d J ω D)
    (sf:W.IsSetFunctionFromTo J s D X) : Finite_d J ω s := by
  let ρ : Env W 1 := ⟨fun _=>s,fun _=>s⟩
  let φ : BinarySchema 1 := {code:=closedₛ vp_fn_graph_code_m (.bound 2) (.bound 1) .newest}
  have sat i a : φ.denote ρ i a↔VpFnGraphCode s i a := by
    simp only [φ,schema_eval]; exact vp_fn_graph_code_sat_l Z.1 _ _ _ _
  exact ZF.finite_defined_image_l J Z hw df φ ρ
    (fun i iD=>by
      obtain ⟨y,yX,iy⟩ := sf.2.2 i iD
      obtain ⟨a,pair⟩ := J.total i y
      exact ⟨a,(sat i a).mpr ⟨y,pair,iy⟩⟩)
    (fun i _ a b ha hb=>by
      obtain ⟨y,pa,iy⟩ := (sat i a).mp ha
      obtain ⟨z,pb,iz⟩ := (sat i b).mp hb
      obtain rfl := sf.1.2 i y z iy iz
      exact kpair_unique_l W Z.1 pa pb)
    (fun a=>⟨fun as₀=>by
      obtain ⟨i,y,pa⟩ := sf.1.1 a as₀
      exact ⟨i,sf.input_mem_of_pairMember ⟨a,pa,as₀⟩,(sat i a).mpr ⟨y,pa,a,pa,as₀⟩⟩,
      fun ⟨i,_,h⟩=>by
        obtain ⟨y,pa,b,pb,bs⟩ := (sat i a).mp h
        exact (kpair_unique_l W Z.1 pa pb).symm ▸ bs⟩)

set_predicate VpNativeLabel / vp_native_label_m (a ξ) in W :=
  ⟪∃ u n y,KPair_d(a,u,y)∧KPair_d(u,ξ,n)⟫

set_predicate VpFlatLabel / vp_flat_label_m (a ξ) in W :=
  ⟪∃ s,KPair_d(a,ξ,s)⟫

include CW in
theorem vp_native_support {ω lam X P R p:W.Domain}
    (hw:W.IsOmega ω) (native:Levy Z ω lam X P R) (pP:W.mem p P) :
    ∃ D,Finite_d J ω D∧W.MemberSubset D lam∧
      ∀ ξ n y,VpNativeAt p ξ n y→W.mem ξ D := by
  obtain ⟨fn,vals⟩ := (native.conditions p).mp pP
  let ρ : Env W 1 := ⟨fun _=>p,fun _=>p⟩
  let φ : UnarySchema 1 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 2)) (vp_native_label_m .newest (.bound 1)))}
  have sat ξ : φ.denote ρ ξ↔∃ a,W.mem a p∧VpNativeLabel a ξ := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_native_label_sat_l Z.1]; rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ lam
  let η : Env W 0 := ⟨Fin.elim0,fun _=>p⟩
  let ψ : BinarySchema 0 := {code:=closedₛ vp_native_label_m (.bound 1) .newest}
  have psat a ξ : ψ.denote η a ξ↔VpNativeLabel a ξ := by
    simp only [ψ,schema_eval]; exact vp_native_label_sat_l Z.1 _ _ _
  have image ξ : W.mem ξ D↔∃ a,W.mem a p∧ψ.denote η a ξ := by
    refine (dr ξ).trans ⟨fun ⟨_,h⟩=>by obtain ⟨a,ap,h⟩ := (sat ξ).mp h; exact ⟨a,ap,(psat a ξ).mpr h⟩,
      fun ⟨a,ap,h⟩=>?_⟩
    obtain ⟨u,n,y,pa,pu⟩ := (psat a ξ).mp h
    obtain ⟨ζ,ζl,m,mw,pv,yζ⟩ := vals u y ⟨a,pa,ap⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pu pv
    exact ⟨ζl,(sat ξ).mpr ⟨a,ap,u,n,y,pa,pu⟩⟩
  have df := ZF.finite_defined_image_l J Z hw fn.2 ψ η
    (fun a ap=>by
      obtain ⟨u,y,pa⟩ := fn.1.1.1 a ap
      obtain ⟨ξ,ξl,n,nw,pu,yl⟩ := vals u y ⟨a,pa,ap⟩
      exact ⟨ξ,(psat a ξ).mpr ⟨u,n,y,pa,pu⟩⟩)
    (fun a _ ξ ζ h k=>by
      obtain ⟨u,n,y,pa,pu⟩ := (psat a ξ).mp h
      obtain ⟨v,m,z,pb,pv⟩ := (psat a ζ).mp k
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pa pb
      exact (kpair_injective_l W pu pv).1) image
  exact ⟨D,df,fun ξ ξD=>((dr ξ).mp ξD).1,fun ξ n y h=>by
    obtain ⟨u,pu,a,pa,ap⟩ := h
    exact (image ξ).mpr ⟨a,ap,(psat a ξ).mpr ⟨u,n,y,pa,pu⟩⟩⟩

include CW in
theorem vp_flat_support {ω lam q:W.Domain} (hw:W.IsOmega ω) (cond:VpFlatCond J ω lam q) :
    ∃ D,Finite_d J ω D∧W.MemberSubset D lam∧∀ ξ s,Entry_d W ξ s q→W.mem ξ D := by
  let ρ : Env W 1 := ⟨fun _=>q,fun _=>q⟩
  let φ : UnarySchema 1 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 2)) (vp_flat_label_m .newest (.bound 1)))}
  have sat ξ : φ.denote ρ ξ↔∃ a,W.mem a q∧VpFlatLabel a ξ := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_flat_label_sat_l Z.1]; rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ lam
  let η : Env W 0 := ⟨Fin.elim0,fun _=>q⟩
  let ψ : BinarySchema 0 := {code:=closedₛ vp_flat_label_m (.bound 1) .newest}
  have psat a ξ : ψ.denote η a ξ↔VpFlatLabel a ξ := by
    simp only [ψ,schema_eval]; exact vp_flat_label_sat_l Z.1 _ _ _
  have image ξ : W.mem ξ D↔∃ a,W.mem a q∧ψ.denote η a ξ := by
    refine (dr ξ).trans ⟨fun ⟨_,h⟩=>by obtain ⟨a,aq,h⟩ := (sat ξ).mp h; exact ⟨a,aq,(psat a ξ).mpr h⟩,
      fun ⟨a,aq,h⟩=>?_⟩
    obtain ⟨s,pa⟩ := (psat a ξ).mp h
    exact ⟨(cond.2.2 ξ s ⟨a,pa,aq⟩).1,(sat ξ).mpr ⟨a,aq,s,pa⟩⟩
  have df := ZF.finite_defined_image_l J Z hw cond.2.1 ψ η
    (fun a aq=>by obtain ⟨ξ,s,pa⟩ := cond.1.1 a aq; exact ⟨ξ,(psat a ξ).mpr ⟨s,pa⟩⟩)
    (fun a _ ξ ζ h k=>by
      obtain ⟨s,pa⟩ := (psat a ξ).mp h
      obtain ⟨t,pb⟩ := (psat a ζ).mp k
      exact (kpair_injective_l W pa pb).1) image
  exact ⟨D,df,fun ξ ξD=>((dr ξ).mp ξD).1,fun ξ s ⟨a,pa,aq⟩=>(image ξ).mpr ⟨a,aq,(psat a ξ).mpr ⟨s,pa⟩⟩⟩

include CW in
theorem vp_native_complete {ω lam X P R B L p D:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (native:Levy Z ω lam X P R) (pP:W.mem p P)
    (flat:VpFlatLevy CW ω lam B L) (df:Finite_d J ω D) (sub:W.MemberSubset D lam) :
    ∃ q,W.mem q B∧
      (∀ ξ,W.mem ξ D→∃ s,Entry_d W ξ s q∧VpNativeRow J ω p ξ s)∧
      (∀ ξ s,Entry_d W ξ s q→W.mem ξ D) := by
  let ρ : Env W 2 := ⟨fun i=>[ω,p].get i,fun _=>p⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_native_row_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat ξ s : φ.denote ρ ξ s↔VpNativeRow J ω p ξ s := by
    simp only [φ,schema_eval]; exact vp_native_row_sat_l J Z.1 _ _ _ _ _
  obtain ⟨V,coll⟩ := ZF.collection_exists_d Z φ ρ D (fun ξ ξD=>by
    obtain ⟨s,h⟩ := vp_native_row_total CW hw ol native pP (sub ξ ξD)
    exact ⟨s,(sat ξ s).mpr h⟩)
  obtain ⟨q,qf,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=D) (Y:=V) coll
  exact ⟨q,(flat.members q).mpr ⟨qf.1,vp_fn_graph_finite CW hw df qf,fun ξ s ξs=>
    ⟨sub ξ (qf.input_mem_of_pairMember ξs),((sat ξ s).mp (read ξ s ξs)).1⟩⟩,
    fun ξ ξD=>by obtain ⟨s,sv,ξs⟩ := qf.2.2 ξ ξD; exact ⟨s,ξs,(sat ξ s).mp (read ξ s ξs)⟩,
    fun ξ s ξs=>qf.input_mem_of_pairMember ξs⟩

#print axioms vp_native_complete
#print axioms vp_native_support
#print axioms vp_flat_support
end UltimateL.HODSeat.RelativeDegree.Vopenka
