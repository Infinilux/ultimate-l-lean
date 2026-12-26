import UBDerivedCanonicalReal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 6000000
set_predicate_rule vp_aux_nv := nv_value_sat_l
section
variable {E : Structure.{0}}
set_predicate VpAuxHasReal / vp_aux_has_real_m (ω F T p x) in E using (Extensional E) :=
  ⟪∃ n ∈ ω,∃ H t C S D b V τ,kpair0_sat_l(p,n,H) ∧ rd_entry0_sat_l(n,t,F) ∧
    kpair0_sat_l(t,C,b) ∧ kpair0_sat_l(b,S,D) ∧ Ha_d[false] (T,V) ∧
    supp_sat_l(C,V) ∧ nv_value_sat_l(H,V,τ,x)⟫
end
attribute [irreducible] vp_aux_has_real_m

include Z ZE in
/-- For each original real x, the condition that x is a literal
valuation of some original common-HOD name at the finite prefix
is an actual dense set of the auxiliary forcing. -/
theorem vp_aux_dense_real (e : FullMap M E) {w R x : M.Domain} {T Q U : E.Domain}
    {ω A A₀ P L F B : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (table : (hb_model_l ZE T).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) F ω B)
    (rows : ∀ n t,Entry_d (hb_model_l ZE T) n t F→VpPrefixRow (hb_model_zf_l ZE T) ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState ω.val F.val p)
    (order : ∀ q p,Entry_d E q p U↔E.mem q Q∧E.mem p Q∧VpAuxLower ZE q p)
    (xr : M.mem x R) :
    ∃ D₀,Dense_set_d E Q U Q D₀∧∀ p,E.mem p D₀↔E.mem p Q∧VpAuxHasReal ω.val F.val T p (e.map x) := by
  let W := hb_model_l ZE T
  let ZW := hb_model_zf_l ZE T
  let KW := ZF.modelsKP ZW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let ρ : Env E 4 := ⟨fun i=>[ω.val,F.val,T,e.map x].get i,fun _=>T⟩
  let φ : UnarySchema 4 := {code:=closedₛ vp_aux_has_real_m (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4)}
  have sat p : φ.denote ρ p↔VpAuxHasReal ω.val F.val T p (e.map x) := by
    simp only [φ,schema_eval]
    exact vp_aux_has_real_sat_l ZE.1 (ρ.push p) (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4)
  obtain ⟨D₀,read⟩ := ZF.separation_exists_d ZE φ ρ Q
  have rd p := (read p).trans (and_congr_right fun _=>sat p)
  refine ⟨D₀,⟨fun p hp=>⟨((rd p).mp hp).1,fun eq=>KP.mem_irrefl_d KE Q (eq ▸ ((rd p).mp hp).1)⟩,?_⟩,rd⟩
  intro p pp pn
  obtain ⟨n,H,C,S,hn,pt,stage,hs,gen⟩ := (vp_aux_state_read ZW ZE j supply.prod table rows).mp ((qs p).mp pp)
  have hc := vp_hod_state_hc Z ZE e real.1 supply hn stage hs
  obtain ⟨m,C',S',hm,nm,long,K₀,sub,hc',projection,gg,r,rg,xin⟩ := vp_hod_prefix_real_capture Z ZE e real dc real' capture supply hn stage gen hs hc xr
  obtain ⟨q,qt⟩ := IE.total m.val K₀
  have qq := (qs q).mpr ((vp_aux_state_read ZW ZE j supply.prod table rows).mpr ⟨m,K₀,C',S',hm,qt,long,sub,gg⟩)
  have qp := vp_aux_lower_of_projection ZW ZE j (((supply.omega.isOrdinal KW).mem hm).transitive.memberSubset nm) pt qt hs projection
  have we := (image_omega_kp_l j.map j.inj j.full ZW KE supply.omega).eq_l ZE.1 real'.1
  have we' : ω.val=e.map w := we
  have xf : Fn0_d ω.val ω.val (e.map x) := we'.symm ▸ fn0_of_function_l KE ((real'.2 _).mp (e.mem.mpr xr))
  obtain ⟨V,τ,τV,supp,val⟩ := vp_canonical_real_support ZW ZE j supply.omega xf (long.order_l ZW) sub gg r rg xin
  obtain ⟨t,_,mt⟩ := table.2.2 m hm
  obtain ⟨C₀,S₀,D,b,tc,bs,row,den⟩ := rows m t mt
  have ce : C'=C₀ := ZW.1.eq_of_same_members _ _ fun a=>(long.conditions a).trans (row.conditions a).symm
  subst C₀
  have mt' := (image_entry_iff_l j.map j.inj j.full (KP.exists_pair KW) ZE.1 m t F).mp mt
  have supp' := (image_supp_l KW ZE.1 j.map j.inj j.full).mp supp
  have has : VpAuxHasReal ω.val F.val T q (e.map x) :=
    ⟨m.val,hm,K₀,t.val,C'.val,S₀.val,D.val,b.val,V.val,τ.val,qt,mt',image_kpair_l j.map j.full tc,image_kpair_l j.map j.full bs,V.property,supp',val⟩
  exact ⟨q,⟨qq,fun eq=>KP.mem_irrefl_d KE Q (eq ▸ qq),(order q p).mpr ⟨qq,pp,qp⟩⟩,(rd q).mpr ⟨qq,has⟩⟩

#print axioms vp_aux_dense_real
end UltimateL.HODSeat.RelativeDegree.Vopenka
