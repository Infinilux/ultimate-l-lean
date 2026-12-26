import UBDerivedAuxHC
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
set_option maxHeartbeats 2500000
include Z ZE in
/-- The demand that a state already hit an arbitrary full HOD dense
set is itself an actual dense subset of the auxiliary forcing. -/
theorem vp_aux_dense_full (e : FullMap M E) {w R : M.Domain} {T Q U : E.Domain}
    {ω A A₀ P L F B D : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (table : (hb_model_l ZE T).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) F ω B)
    (rows : ∀ n t,Entry_d (hb_model_l ZE T) n t F→VpPrefixRow (hb_model_zf_l ZE T) ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState ω.val F.val p)
    (order : ∀ q p,Entry_d E q p U↔E.mem q Q∧E.mem p Q∧VpAuxLower ZE q p)
    (dense : Dense_set_d (hb_model_l ZE T) P L P D) :
    ∃ D₀,Dense_set_d E Q U Q D₀∧∀ p,E.mem p D₀↔E.mem p Q∧
      ∃ n H a,KPair_d E p n H∧E.mem a H∧E.mem a D.val := by
  let W := hb_model_l ZE T
  let ZW := hb_model_zf_l ZE T
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let ρ : Env E 1 := ⟨fun _=>D.val,fun _=>D.val⟩
  let φ : UnarySchema 1 := {code:=closedₛ set[2] ⟪∃ n H a,
    ⌜kpair0_m⌝ₚ(⌜(.bound 0 : Term 2)⌝ₛ,n,H) ∧ a ∈ H ∧ a ∈ ⌜(.bound 1 : Term 2)⌝ₛ⟫}
  have sat p : φ.denote ρ p↔∃ n H a,KPair_d E p n H∧E.mem a H∧E.mem a D.val := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,kpair0_sat_l ZE.1,
      Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨D₀,read⟩ := ZF.separation_exists_d ZE φ ρ Q
  have rd p := (read p).trans (and_congr_right fun _=>sat p)
  refine ⟨D₀,⟨fun p hp=>⟨((rd p).mp hp).1,fun eq=>KP.mem_irrefl_d KE Q (eq ▸ ((rd p).mp hp).1)⟩,?_⟩,rd⟩
  intro p pp pn
  obtain ⟨n,H,C,S,hn,pt,stage,hs,gen⟩ := (vp_aux_state_read ZW ZE j supply.prod table rows).mp ((qs p).mp pp)
  obtain ⟨m,C',S',hm,nm,long,K₀,sub,hc,⟨a,aD,ah⟩,projection,gg⟩ := vp_hod_full_dense_hit Z ZE e real dc real' supply hn stage gen hs dense
  obtain ⟨q,qt⟩ := IE.total m.val K₀
  have qq := (qs q).mpr ((vp_aux_state_read ZW ZE j supply.prod table rows).mpr ⟨m,K₀,C',S',hm,qt,long,sub,gg⟩)
  have qp := vp_aux_lower_of_projection ZW ZE j nm pt qt hs projection
  exact ⟨q,⟨qq,fun eq=>KP.mem_irrefl_d KE Q (eq ▸ qq),(order q p).mpr ⟨qq,pp,qp⟩⟩,
    (rd q).mpr ⟨qq,m.val,K₀,a.val,qt,ah,aD⟩⟩

#print axioms vp_aux_dense_full
end UltimateL.HODSeat.RelativeDegree.Vopenka
