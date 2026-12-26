import UltimateL_WoodinGHSteelHCTwoForcing

/-! Actual size budgets and native predicate names for the forward
half of Steel §5.1.  The two predicates have the same forcing and
checked map, rather than independent interpretations of new reals. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include C in
theorem steel_query_context_of_small {w L P U ν : M.Domain}
    (hw : M.IsOmega w) (lim : M.IsLimitOrdinal L)
    (woodins : ∀ η, M.mem η L → ∃ δ, M.mem δ L ∧ M.mem η δ ∧ Woodin_d I δ)
    (strong : M.IsStrongLimitCardinal I L) (O : Cond_order_d M P U P)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (small : M.CardinalLessOrEqual I P ν) (νL : M.mem ν L) :
    Nonempty (SteelQueryContext C w L P U) := by
  obtain ⟨δ,dL,νd,wd⟩ := woodins ν νL
  obtain ⟨w',_,hw',wδ,reg,_,_,_⟩ := wd
  have same := hw'.eq_l Z.1 hw
  subst w'
  have sw := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wδ)
  have sd := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset νd)
  obtain ⟨j,jf⟩ := small
  obtain ⟨i,ii⟩ := sd
  have ps := ZF.exists_compositionInjection Z I jf ii
  have inf : M.IsInfiniteCardinal I w δ := ⟨reg.isCardinal,sw⟩
  obtain ⟨W,pow⟩ := ZF.exists_powerSet Z w
  obtain ⟨τ,τL,size⟩ := ZF.strong_power_bound_l I Z strong dL sw pow
  obtainₛ B,pair := ⟪w × P⟫ using I
  obtain ⟨Pwr,pwr⟩ := ZF.exists_powerSet Z B
  obtain ⟨μ,μL,nm⟩ := ZF.strong_power_bound_l I Z strong dL
    (ZF.infinite_product_l I Z hw inf sw ps pair) pwr
  obtain ⟨digits,dp⟩ := npair_exists_l I Z hw
  exact ⟨hw,lim,woodins,strong,lim.1.transitive δ dL w wδ,O,count,W,τ,pow,size,τL,
    B,Pwr,μ,μL,⟨pair,pwr,nm⟩,digits,dp⟩

variable {w L P U : M.Domain} (c : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l c.order Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)
  (ground : ∀ z, Gval_d M P U P G z (e.map z))

include c g e ground in
theorem steel_native_query_name {R A : M.Domain} {S : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (native : SteelMeasuredBelow (M:=M) w R L A) :
    ∃ (B : E.Domain) (Γ Q F T V : M.Domain),
      SteelNamedPair C w P U Γ Q F T V ∧ E.MemberSubset B S ∧
      (∀ x, M.mem x A ↔ Tp_projection_d I w w Q F T x) ∧
      (∀ x, E.mem x B ↔ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x) ∧
      SteelQuery C c g e (fun x => M.mem x A) (fun x => E.mem x B) := by
  obtain ⟨b,bL,hi⟩ := steel_query_budget C c w c.wL
  obtain ⟨κ,X,Q₀,F₀,T₀,U₀,bκ,kL,src,law⟩ :=
    steel_weak_cofinal_of_native C c.lim c.strong c.wL c.large real native b bL
  obtain ⟨_,wκ,τκ,μκ⟩ := hi κ kL bκ
  obtain ⟨Γ,Q,F,T,V,_,all,rd⟩ := steel_weak_uniform_named_pair C c.omega
    (c.lim.1.mem kL) wκ τκ c.pow c.size src c.count
  have named := all c.order μκ c.nm
  have old x (fr : Fn0_d w w x) : M.mem x A ↔ Tp_projection_d I w w Q F T x :=
    ((rd Z (FullMap.identity M) x).trans (law x fr)).symm
  have oldAll x : M.mem x A ↔ Tp_projection_d I w w Q F T x := by
    constructor
    · intro xa
      exact (old x (fn0_of_function_l K ((real.2 x).mp (native.1 x xa)))).mp xa
    · intro h
      have fr : Fn0_d w w x := h.elim (fun _ d => fn0_of_function_l K d.2.2.1)
      exact (old x fr).mpr h
  let d : E.Domain := e.map w
  let Q' : E.Domain := e.map Q
  let F' : E.Domain := e.map F
  let T' : E.Domain := e.map T
  let z := ZE
  let j := J
  obtainₛ B,bb := ⟪x ∈ S | tp_projection_sat_l(d,d,Q',F',T',x)⟫
  have read x : E.mem x B ↔
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x := by
    refine (bb x).trans ?_
    exact and_iff_right_of_imp (fun ⟨_,_,_,left⟩ => (real'.2 x).mpr left.1)
  have q := steel_query_of_named_native C c g e ground real native named old
  exact ⟨B,Γ,Q,F,T,V,named,fun x h => ((bb x).mp h).1,oldAll,read,
    SteelQuery.congr C c g e q (fun _ _ => Iff.rfl) (fun x _ => (read x).symm)⟩

include c g e ground in
theorem steel_named_hc_joint_forward {R A₀ A₁ : M.Domain} {S : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (left : SteelMeasuredBelow (M:=M) w R L A₀) (right : SteelMeasuredBelow (M:=M) w R L A₁)
    {n} (φ : HcTwoFormula n) (v : Fin n → M.Domain) (hc : ∀ i, Kh_counted_d w (v i)) :
    ∃ (B₀ B₁ : E.Domain) (Γ₀ Q₀ F₀ T₀ V₀ Γ₁ Q₁ F₁ T₁ V₁ : M.Domain),
      SteelNamedPair C w P U Γ₀ Q₀ F₀ T₀ V₀ ∧ SteelNamedPair C w P U Γ₁ Q₁ F₁ T₁ V₁ ∧
      (∀ x, M.mem x A₀ ↔ Tp_projection_d I w w Q₀ F₀ T₀ x) ∧
      (∀ x, M.mem x A₁ ↔ Tp_projection_d I w w Q₁ F₁ T₁ x) ∧
      (∀ x, E.mem x B₀ ↔ Tp_projection_d J (e.map w) (e.map w) (e.map Q₀) (e.map F₀) (e.map T₀) x) ∧
      (∀ x, E.mem x B₁ ↔ Tp_projection_d J (e.map w) (e.map w) (e.map Q₁) (e.map F₁) (e.map T₁) x) ∧
      (φ.truth (Kh_counted_d w) A₀ A₁ v ↔
        φ.truth (Kh_counted_d (e.map w)) B₀ B₁ (e.map ∘ v)) := by
  obtain ⟨B₀,Γ₀,Q₀,F₀,T₀,V₀,n₀,s₀,h₀,h₀',q₀⟩ := steel_native_query_name C c g e ground real real' left
  obtain ⟨B₁,Γ₁,Q₁,F₁,T₁,V₁,n₁,s₁,h₁,h₁',q₁⟩ := steel_native_query_name C c g e ground real real' right
  have dc := ZFC.dc_l J (preserves_zfc_l c.order C g) real'.1
  exact ⟨B₀,B₁,Γ₀,Q₀,F₀,T₀,V₀,Γ₁,Q₁,F₁,T₁,V₁,n₀,n₁,h₀,h₁,h₀',h₁',
    steel_hc_two_formula_truth C c g e ground real real' left.1 right.1 s₀ s₁ q₀ q₁ dc φ v hc⟩

#print axioms steel_query_context_of_small
#print axioms steel_native_query_name
#print axioms steel_named_hc_joint_forward
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
