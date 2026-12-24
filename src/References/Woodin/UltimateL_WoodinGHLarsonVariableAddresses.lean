import UltimateL_WoodinGHModOrdinalQuotient

/-! Actual products of variable ordinal bounds. The literal bounded
family and its almost-everywhere saturation have the very same ordinal
address map, restricted to the literal family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhVarAddressAt / ghVarAddressAt_m (V f d) in M :=
  ⟪∃ Y x, rd_entry0_sat_l(d,Y,V) ∧ rd_entry0_sat_l(d,x,f) ∧ x ∈ Y⟫

set_predicate GhVarAddressEvery / ghVarAddressEvery_m (D V f) in M :=
  ⟪∀ d ∈ D, GhVarAddressAt(V,f,d)⟫

set_predicate GhVarAddressLarge / ghVarAddressLarge_m (U V f) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, GhVarAddressAt(V,f,d)⟫

private set_predicate GhVarAddressEq / ghVarAddressEq_m (a b) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

structure GhVarOrdinalAddress (D U κ H δ q : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  function : M.IsSetFunctionFromTo J q H δ
  onto : M.IsSetSurjectiveOnto J q H δ
  read : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
    (a = b ↔ Rp_eq_d κ U f g) ∧ (M.mem a b ↔ GhRankModLt (M:=M) D U f g)

structure GhVarAddressBound (D W V κ z : M.Domain) : Prop where
  functions : Fn0_d D W V
  zeroBound : M.mem z κ
  bound : ∀ d Y, Rd_entry_d d Y V → M.MemberSubset Y κ
  containsZero : ∀ d Y, Rd_entry_d d Y V → M.mem z Y

include Z in
theorem gh_var_address_families (D U V κ : M.Domain) :
    ∃ H₀ H,
      (∀ f, M.mem f H₀ ↔ Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f) ∧
      (∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f) := by
  obtainₛ F,space := ⟪D ⟶ κ⟫ using J
  have fn f : M.mem f F ↔ Fn0_d D κ f :=
    (space f).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  obtainₛ H₀,read₀ := ⟪f ∈ F | GhVarAddressEvery(D,V,f)⟫
  obtainₛ H,read := ⟪f ∈ F | GhVarAddressLarge(U,V,f)⟫
  exact ⟨H₀,H,fun f => (read₀ f).trans (and_congr (fn f) Iff.rfl),
    fun f => (read f).trans (and_congr (fn f) Iff.rfl)⟩

include Z in
theorem gh_var_address_every_iff {D W V κ f : M.Domain} (v : Fn0_d D W V)
    (ff : Fn0_d D κ f) :
    GhVarAddressEvery (M:=M) D V f ↔ ∀ d x Y, Rd_entry_d d x f → Rd_entry_d d Y V → M.mem x Y := by
  constructor
  · intro h d x Y dx dY
    obtain ⟨Y',x',dY',dx',xx⟩ := h d (ff.bound_l dx).1
    have e := (fn0_function_l K ff).1.2 d x' x dx' dx
    have j := (fn0_function_l K v).1.2 d Y' Y dY' dY
    exact e ▸ j ▸ xx
  · intro h d dd
    obtain ⟨x,_,dx⟩ := ff.2.1 d dd
    obtain ⟨Y,_,dY⟩ := v.2.1 d dd
    exact ⟨Y,x,dY,dx,h d x Y dx dY⟩

include Z in
theorem gh_var_address_const {D W V κ z : M.Domain} (bounds : GhVarAddressBound (M:=M) D W V κ z) :
    ∃ f, Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f := by
  obtainₛ f,ff,read := ⟪D ↦ z⟫ using J via bounds.zeroBound
  exact ⟨f,fn0_of_function_l K ff,fun d dd => by
    obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d dd
    exact ⟨Y,z,dY,(read d z).mpr ⟨dd,rfl⟩,bounds.containsZero d Y dY⟩⟩

include Z in
/-- Patch one representative at invalid coordinates, within the
original full domain. This is an actual function, and its equality
class is unchanged. -/
theorem gh_var_address_repair {D U W V κ z f : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ff : Fn0_d D κ f) (supported : GhVarAddressLarge (M:=M) U V f) :
    ∃ g, Fn0_d D κ g ∧ GhVarAddressEvery (M:=M) D V g ∧ Rp_eq_d κ U f g := by
  obtain ⟨A,au,hit⟩ := supported
  obtainₛ (point) g,gf,read := ⟪d ∈ D ↦ a ∈ κ |
    (d ∈ A ∧ rd_entry0_sat_l(d,a,f)) ∨ (d ∉ A ∧ GhVarAddressEq(a,z))⟫ using J
  case value =>
    intro d dd
    by_cases da : M.mem d A
    · obtain ⟨a,ak,fa⟩ := ff.2.1 d dd
      exact ⟨a,ak,.inl ⟨da,fa⟩,fun b h => (fn0_function_l K ff).1.2 d a b fa
        (h.resolve_right (fun t => t.1 da)).2⟩
    · exact ⟨z,bounds.zeroBound,.inr ⟨da,rfl⟩,
        fun b h => (h.resolve_left (fun t => da t.1)).2.symm⟩
  refine ⟨g,fn0_of_function_l K gf,?_,?_⟩
  · intro d dd
    by_cases da : M.mem d A
    · obtain ⟨Y,x,dY,dx,xy⟩ := hit d da
      exact ⟨Y,x,dY,(read d x).mpr ⟨dd,.inl ⟨da,dx⟩⟩,xy⟩
    · obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d dd
      exact ⟨Y,z,dY,(read d z).mpr ⟨dd,.inr ⟨da,rfl⟩⟩,bounds.containsZero d Y dY⟩
  · refine ⟨A,au,fun d da => ?_⟩
    have dd := base.bounds A au d da
    obtain ⟨x,xk,dx⟩ := ff.2.1 d dd
    exact ⟨x,xk,dx,(read d x).mpr ⟨dd,.inl ⟨da,dx⟩⟩⟩

/-- The one quotient of the saturated family already computes the
literal pointwise product's exact order type. The graph on the literal
product is just a native restriction, not a second choice of addresses. -/
theorem gh_var_address_quotients {w D U W V κ z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (ord : M.IsOrdinal κ)
    (bounds : GhVarAddressBound (M:=M) D W V κ z) :
    ∃ H₀ H δ q₀ q,
      (∀ f, M.mem f H₀ ↔ Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f) ∧
      (∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f) ∧
      GhVarOrdinalAddress Z D U κ H₀ δ q₀ ∧ GhVarOrdinalAddress Z D U κ H δ q ∧
      M.IsRestrictionOf J q₀ q H₀ := by
  obtain ⟨H₀,H,f₀,fs⟩ := gh_var_address_families Z D U V κ
  have sub : M.MemberSubset H₀ H := fun f h =>
    let a := (f₀ f).mp h
    (fs f).mpr ⟨a.1,D,ultra.1.2.1,a.2⟩
  obtain ⟨f,ff,all⟩ := gh_var_address_const Z bounds
  have nonempty : ∃ g, M.mem g H := ⟨f,sub f ((f₀ f).mpr ⟨ff,all⟩)⟩
  obtain ⟨δ,q,od,qf,onto,read⟩ := gh_rank_mod_addresses Z hw dc cc ultra ord
    (fun f h => ((fs f).mp h).1) nonempty
  obtain ⟨q₀,res⟩ := ZF.exists_restriction Z J q H₀
  refine ⟨H₀,H,δ,q₀,q,f₀,fs,⟨od,res.isSetFunctionFromTo qf sub,?_,?_⟩,
    ⟨od,qf,onto,read⟩,res⟩
  · intro a ad
    obtain ⟨g,gh,ga⟩ := onto a ad
    obtain ⟨f,ff,fp,eq⟩ := gh_var_address_repair Z ultra.1.base_l bounds
      ((fs g).mp gh).1 ((fs g).mp gh).2
    have fh₀ := (f₀ f).mpr ⟨ff,fp⟩
    obtain ⟨b,_,fb⟩ := qf.2.2 f (sub f fh₀)
    have e := ((read g f a b ga fb).1).mpr eq
    exact ⟨f,fh₀,(res.2 f a).mpr ⟨fh₀,e.symm ▸ fb⟩⟩
  · intro f g a b fa gb
    exact read f g a b ((res.2 f a).mp fa).2 ((res.2 g b).mp gb).2

#print axioms gh_var_address_families
#print axioms gh_var_address_every_iff
#print axioms gh_var_address_repair
#print axioms gh_var_address_quotients
end UltimateL.Intro.RankMarker
