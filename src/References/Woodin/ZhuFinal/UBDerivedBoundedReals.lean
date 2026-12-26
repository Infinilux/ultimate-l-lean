import UBDerivedAuxCofinalPrefixes
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M W E X : Structure.{0}} (Z : M.Models ZF) (ZW : W.Models ZF) (ZE : E.Models ZF) (ZX : X.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
local_alias "KX" => ZF.modelsKP ZX
local_alias "IX" => kp_pair_l KX
set_option maxHeartbeats 4000000

include ZE ZX in
theorem vp_nv_value_image (k : FullMap E X) {H V τ x : E.Domain}
    (value : Nv_value_d (M:=E) H V τ x) : Nv_value_d (M:=X) (k.map H) (k.map V) (k.map τ) (k.map x) := by
  obtain ⟨τV,R,B,F,edges,ev,read⟩ := value
  obtain ⟨ed',ev'⟩ := nv_eval_image_l ZE ZX k.map k.inj k.full edges ev
  exact ⟨k.mem.mpr τV,k.map R,k.map B,k.map F,ed',ev',
    (image_entry_iff_l k.map k.inj k.full (KP.exists_pair KE) ZX.1 τ x F).mp read⟩

include ZE ZX in
theorem vp_nv_value_descends (k : FullMap E X) {H P V τ : E.Domain} {x : X.Domain}
    (hs : E.MemberSubset H P) (supp : Supp_d E P V) (τV : E.mem τ V)
    (value : Nv_value_d (M:=X) (k.map H) (k.map V) (k.map τ) x) : ∃ y,k.map y=x := by
  obtain ⟨R,B,F,edges,ev⟩ := nv_eval_exists_l ZE H V
  obtain ⟨y,yB,ty⟩ := ev.function.2.1 τ τV
  obtain ⟨_,U,C,G,eu,eg,tx⟩ := value
  obtain ⟨ed',ev'⟩ := nv_eval_image_l ZE ZX k.map k.inj k.full edges ev
  have hs' := (image_subset_iff_l k.map k.inj k.full).mpr hs
  have supp' := (image_supp_l KE ZX.1 k.map k.inj k.full).mp supp
  exact ⟨y,actual_support_values_cohere ZX hs' supp' supp' ed' eu ev' eg _ _ _
    ((image_entry_iff_l k.map k.inj k.full (KP.exists_pair KE) ZX.1 τ y F).mp ty) tx⟩

/-- The genuine union of the real carriers of all original finite
prefix forcing extensions, interpreted by actual supported name
valuations in the auxiliary extension. Here F is the actual full
product generic. No new-real assertion for the auxiliary forcing
itself is made or needed. -/
def VpBoundedReal (ZW : W.Models ZF) (j : FullMap W E) (k : FullMap E X)
    (ω A : W.Domain) (F x : X.Domain) : Prop :=
  Fn0_d (k.map (j.map ω)) (k.map (j.map ω)) x∧
  ∃ n C S H V τ,W.mem n ω∧Fp_prefix_d ZW ω A n C S∧X.MemberSubset H (k.map (j.map C))∧
    (∀ p,X.mem (k.map (j.map p)) H↔W.mem p C∧∃ q,X.mem (k.map (j.map q)) F∧Fp_le_d (kp_pair_l (ZF.modelsKP ZW)) q p)∧
    W.mem τ V∧Supp_d W C V∧Nv_value_d (M:=X) H (k.map (j.map V)) (k.map (j.map τ)) x

include Z ZW ZE ZX in
/-- Exact equality of symmetric bounded-prefix reals and the
original AD universe's real set, in any actual auxiliary extension.
Neither generic extension is assumed to satisfy DC, and auxiliary
forcing may add other reals outside this bounded carrier. -/
theorem vp_bounded_reals_equal (e : FullMap M E) (j : FullMap W E) (k : FullMap E X)
    {w R : M.Domain} {T Q : E.Domain} {ω A A₀ P L Ftab B : W.Domain} {F : X.Domain} {G : E.Domain→Prop}
    (real : Baire_d I w R) (real' : Baire_d IE (e.map w) (e.map R))
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀)
    (hod : ∀ V:E.Domain,Hb_d T V→∃ a:W.Domain,j.map a=V)
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J Ftab ω B)
    (rows : ∀ n t,Entry_d W n t Ftab→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map Ftab) p) (proper : ∀ p,G p→E.mem p Q)
    (gen : Generic_d W P L P (VpAuxUnion ZW j P G))
    (hits : ∀ x,M.mem x R→∃ z,G z∧VpAuxHasReal (j.map ω) (j.map Ftab) T z (e.map x))
    (Fread : ∀ p,X.mem (k.map (j.map p)) F↔VpAuxUnion ZW j P G p) :
    ∀ x,X.mem x (k.map (e.map R))↔VpBoundedReal ZW j k ω A F x := by
  -- Keep the existing public parameter for compatibility.
  have _ := real
  have we := (image_omega_kp_l j.map j.inj j.full ZW KE hw).eq_l ZE.1 real'.1
  intro x
  constructor
  · intro xr
    obtain ⟨x₀,xR,rfl⟩ := (k.full (e.map R) x).mp xr
    obtain ⟨x₁,xrM,rfl⟩ := (e.full R x₀).mp xR
    obtain ⟨z,gz,has⟩ := hits x₁ xrM
    have state := (qs z).mp (proper z gz)
    obtain ⟨n,H,C,S,V,τ,hn,pair,stage,hs,small,τV,supp,val⟩ := vp_aux_named_state_read ZE ZW j hod prod table rows state has
    have proj := vp_aux_union_projection ZW ZE j hw fa prod stage hn gz pair small gen
    have xf : Fn0_d (j.map ω) (j.map ω) (e.map x₁) := we.symm ▸ fn0_of_function_l KE ((real'.2 _).mp (e.mem.mpr xrM))
    refine ⟨(rq_fn_image_l ZE ZX k.map k.inj k.full _ _ _).mp xf,
      n,C,S,k.map H,V,τ,hn,stage,(image_subset_iff_l k.map k.inj k.full).mpr hs,?_,τV,supp,vp_nv_value_image ZE ZX k val⟩
    intro p
    constructor
    · intro hp
      have h := k.mem.mp hp
      have pC := (small.proper p h).1
      obtain ⟨_,q,gq,qp⟩ := (proj p pC).mp h
      exact ⟨pC,q,(Fread q).mpr gq,qp⟩
    · rintro ⟨pC,q,gq,qp⟩
      exact k.mem.mpr ((proj p pC).mpr ⟨pC,q,(Fread q).mp gq,qp⟩)
  · rintro ⟨xf,n,C,S,H,V,τ,hn,stage,hs,read,τV,supp,val⟩
    obtain ⟨H₀,sub,rd⟩ := vp_aux_prefix_descends ZW ZE j hw fa prod hn stage table rows qs proper gen
    have heq : H=k.map H₀ := by
      apply ZX.1.eq_of_same_members
      intro a
      constructor
      · intro aH
        obtain ⟨p,pC,rfl⟩ := (k.full (j.map C) a).mp (hs a aH)
        obtain ⟨p₀,pC₀,rfl⟩ := (j.full C p).mp pC
        obtain ⟨_,q,gq,qp⟩ := (read p₀).mp aH
        exact k.mem.mpr ((rd p₀).mpr ⟨pC₀,q,(Fread q).mp gq,qp⟩)
      · intro aH
        obtain ⟨p,pH,rfl⟩ := (k.full H₀ a).mp aH
        obtain ⟨p₀,pC,rfl⟩ := (j.full C p).mp (sub p pH)
        obtain ⟨_,q,gq,qp⟩ := (rd p₀).mp pH
        exact (read p₀).mpr ⟨pC,q,(Fread q).mpr gq,qp⟩
    subst H
    obtain ⟨y,ey⟩ := vp_nv_value_descends ZE ZX k sub ((image_supp_l KW ZE.1 j.map j.inj j.full).mp supp) (j.mem.mpr τV) val
    subst x
    have yf : Fn0_d (j.map ω) (j.map ω) y := (rq_fn_image_l ZE ZX k.map k.inj k.full _ _ _).mpr xf
    exact k.mem.mpr ((real'.2 y).mpr (fn0_function_l KE (we ▸ yf)))

#print axioms vp_nv_value_image
#print axioms vp_nv_value_descends
#print axioms vp_bounded_reals_equal
end UltimateL.HODSeat.RelativeDegree.Vopenka
