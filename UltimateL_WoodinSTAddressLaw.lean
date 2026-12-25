import UltimateL_WoodinSTSourceData

/-! Both the variable address ordinal and its complete quotient map
are uniquely determined. We keep the saturated product, so arbitrary
representatives can be used to read the forcing atoms. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w κ G U V D H X q : M.Domain}

set_predicate GhSTTraceMeasure / ghSTTraceMeasure_m (G U D) in M :=
  ⟪∀ A, A ∈ D ↔ A ∈ U ∧ A ⊆ G⟫

set_predicate GhSTReducedEq / ghSTReducedEq_m (κ D f g) in M :=
  ⟪∃ A ∈ D, ∀ d ∈ A, ∃ x ∈ κ, rd_entry0_sat_l(d,x,f) ∧ rd_entry0_sat_l(d,x,g)⟫

set_option maxHeartbeats 2300000 in
set_predicate GhSTAddress / ghSTAddress_m (κ G D V X q) in M using Z, Z.1, J :=
  ⟪∃ H, (∀ f, f ∈ H ↔ fn0_sat_l(G,κ,f) ∧ GhVarAddressLarge(D,V,f)) ∧
    Formula.satisfies_isOrdinal_iff(X) ∧ Formula.satisfies_isFunctionFromTo_iff(q,H,X) ∧
    Formula.satisfies_isSurjectiveOnto_iff(q,H,X) ∧
    ∀ f g a b, rd_entry0_sat_l(f,a,q) → rd_entry0_sat_l(g,b,q) →
      (Formula.satisfies_extensionalEq_iff_eq(a,b) ↔ GhSTReducedEq(κ,D,f,g)) ∧
      (a ∈ b ↔ GhRankModLt(G,D,f,g))⟫

theorem gh_st_address_intro
    (read : ∀ f, M.mem f H ↔ Fn0_d G κ f ∧ GhVarAddressLarge (M:=M) D V f)
    (h : GhVarOrdinalAddress Z G D κ H X q) :
    GhSTAddress Z κ G D V X q :=
  ⟨H,read,h.ordinal,h.function,h.onto,h.read⟩

theorem gh_st_address_unique {X' q' : M.Domain}
    (h : GhSTAddress Z κ G D V X q) (g : GhSTAddress Z κ G D V X' q') :
    X=X' ∧ q=q' := by
  obtain ⟨L,lf,lo,funL,ontoL,l⟩ := h
  obtain ⟨R,rf,ro,funR,ontoR,r⟩ := g
  have eq : L=R := Z.1.eq_of_same_members _ _ fun f => (lf f).trans (rf f).symm
  subst R
  have left : GhVarOrdinalAddress Z G D κ L X q := ⟨lo,funL,ontoL,l⟩
  have right : GhVarOrdinalAddress Z G D κ L X' q' := ⟨ro,funR,ontoR,r⟩
  obtain ⟨T,bij,read,ord⟩ := gh_var_address_order_iso Z left right
  obtain ⟨eq,fix⟩ := gh_var_ordinal_iso_identity Z lo ro bij ord
  refine ⟨eq,gh_st_entry_ext Z funL.1.1 funR.1.1 ?_⟩
  intro f x
  constructor
  · intro fx
    obtain ⟨y,_,fy⟩ := funR.2.2 f (funL.input_mem_of_pairMember fx)
    exact (fix x y ((read x y).mpr ⟨funL.output_mem_of_pairMember fx,f,fx,fy⟩)).symm ▸ fy
  intro fx
  obtain ⟨y,_,fy⟩ := funL.2.2 f (funR.input_mem_of_pairMember fx)
  exact fix y x ((read y x).mpr ⟨funL.output_mem_of_pairMember fy,f,fy,fx⟩) ▸ fy

theorem gh_st_hartogs_unique {κ' : M.Domain} (h : M.IsHartogsNumber J κ w)
    (g : M.IsHartogsNumber J κ' w) : κ=κ' := by
  apply Z.1.eq_of_same_members
  intro x
  exact ⟨fun xk => (g.2 x (h.1.mem xk)).mpr ((h.2 x (h.1.mem xk)).mp xk),
    fun xk => (h.2 x (g.1.mem xk)).mpr ((g.2 x (g.1.mem xk)).mp xk)⟩

#print axioms gh_st_address_intro
#print axioms gh_st_address_unique
end UltimateL.Intro.RankMarker
