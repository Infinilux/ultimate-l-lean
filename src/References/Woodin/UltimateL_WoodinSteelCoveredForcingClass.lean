import UltimateL_WoodinSteelActualCommonBudgets
import UltimateL_WoodinFixedChartNamedLift

/-! Every forcing presentation in the covered inaccessible rank is
literally common, with an actual native infinite cardinal bound below
iκ. No enumeration of the forcing, or bound on the single generic,
is supplied by the caller. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem above_small {L α : M.Domain}
    (st : M.IsStrongLimitCardinal I L) (al : M.mem α L) :
    ∃ ν, M.mem ν L ∧ M.IsCardinal I ν ∧ M.mem α ν := by
  obtain ⟨ν,h⟩ := ZF.exists_hartogsNumber Z I α
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z α
  obtain ⟨μ,mt,le⟩ := ZF.ordinal_small_bound_l I Z st.1.1 (st.2 α al B pow)
  have lt : M.mem ν L := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.1 (st.1.1.mem mt) with eq | low | high
    · exact eq.symm ▸ mt
    · exact st.1.1.transitive μ mt ν low
    · obtain ⟨m,mf⟩ := (h.2 μ (st.1.1.mem mt)).mp high
      obtain ⟨b,bf⟩ := le
      exact ((ZF.cardinalLess_powerSet Z I pow).2 (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_singletonInjectionToPowerSet Z I pow) (ZF.exists_compositionInjection Z I bf mf))).elim
  exact ⟨ν,lt,h.isCardinal Z I,(h.2 α (st.1.1.mem al)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))⟩

include C in
theorem steel_covered_forcings_common {w κ L X R A V Y S B i κ' : M.Domain}
    (hw : M.IsOmega w) (wL : M.mem w L) (reg : M.IsRegularCardinal I L) (sl : M.IsStrongLimitCardinal I L)
    (rL : V_d I L V) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') :
    let ne : Nonempty {a // M.mem a Y} := ⟨⟨w,strong.omega_mem⟩⟩
    let N := rt_model_l Y ne
    let d := nativeInclusion strong.transitive ne
    ∃ CN : N.Models ZFC, ∃ ω p : N.Domain, d.map ω = w ∧ d.map p = κ' ∧
      ∀ P O, M.mem P V → M.mem O V → Cond_order_d M P O P →
        ∃ P₀ O₀ μ : N.Domain, d.map P₀ = P ∧ d.map O₀ = O ∧
          Cond_order_d N P₀ O₀ P₀ ∧ N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) ω μ ∧
          N.mem μ p ∧ SubsetCover d μ ∧ N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) P₀ μ := by
  intro ne N d
  obtain ⟨_,_,_,dm,em,_,target⟩ := strong.models
  let CN := target.membership_l I Z hw dm ne
  let ZN := ZFC.models_zf_l CN
  let K := ZF.modelsKP ZN
  let J := kp_pair_l K
  let ω : N.Domain := ⟨w,strong.omega_mem⟩
  let p : N.Domain := ⟨κ',em.1.1.output_mem_of_pairMember strong.critical.image⟩
  refine ⟨CN,ω,p,rfl,rfl,?_⟩
  intro P O pv ov order
  let P₀ : N.Domain := ⟨P,strong.cover P pv⟩
  let O₀ : N.Domain := ⟨O,strong.cover O ov⟩
  obtain ⟨ν,νL,f,fi⟩ := ZFC.inaccessible_member_small_l C hw wL reg sl rL pv
  obtain ⟨μ,μL,card,νμ,wμ⟩ : ∃ μ, M.mem μ L ∧ M.IsCardinal I μ ∧ M.mem ν μ ∧ M.mem w μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (sl.1.1.mem νL) (hw.isOrdinal (ZF.modelsKP Z)) with eq | lt | gt
    · obtain ⟨μ,μL,c,wμ⟩ := above_small C sl wL
      exact ⟨μ,μL,c,eq.symm ▸ wμ,wμ⟩
    · obtain ⟨μ,μL,c,wμ⟩ := above_small C sl wL
      exact ⟨μ,μL,c,c.1.transitive w wμ ν lt,wμ⟩
    · obtain ⟨μ,μL,c,νμ⟩ := above_small C sl νL
      exact ⟨μ,μL,c,νμ,c.1.transitive ν νμ w gt⟩
  have μV := ZF.v_ordinal_mem_l I Z rL μL
  let μ₀ : N.Domain := ⟨μ,strong.cover μ μV⟩
  have card₀ : N.IsCardinal J μ₀ := KP.kp_cardinal_reflect_l K (ZF.modelsKP Z) d.map d.inj d.full card
  obtain ⟨k,kf⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset νμ)
  obtain ⟨h,hi⟩ := ZF.exists_compositionInjection Z I fi kf
  obtain ⟨C₀,cV,pC,μC⟩ := v_joint_bound_l I rL pv μV
  have hV := v_relation_mem_l I rL reg.isLimitOrdinal cV (F:=h) (fun t ht => by
    obtain ⟨a,b,ab⟩ := hi.1.1.1 t ht
    exact ⟨a,pC a (hi.1.input_mem_of_pairMember ⟨t,ab,ht⟩),b,μC b (hi.1.output_mem_of_pairMember ⟨t,ab,ht⟩),ab⟩)
  let h₀ : N.Domain := ⟨h,strong.cover h hV⟩
  have hf := (rt_fn_l strong.transitive ne Z.1 P₀ μ₀ h₀).mpr (fn0_of_function_l (ZF.modelsKP Z) hi.1)
  have inj : N.IsSetInjectionFromTo J h₀ P₀ μ₀ := ⟨fn0_function_l K hf,fun a b c ac bc =>
    Subtype.ext (hi.2 _ _ _ ((rt_entry_l strong.transitive ne Z.1 a c h₀).mp ac)
      ((rt_entry_l strong.transitive ne Z.1 b c h₀).mp bc))⟩
  refine ⟨P₀,O₀,μ₀,rfl,rfl,image_cond_order_reflect_l K Z.1 d.map d.inj d.full order,
    ⟨card₀,ZF.exists_inclusionInjection ZN J (card₀.1.transitive.memberSubset (show N.mem ω μ₀ from wμ))⟩,
    strong.above μ μL,?_,h₀,inj⟩
  intro t sub
  exact ⟨⟨t,strong.cover t (v_subset_mem_l I rL μV sub)⟩,rfl⟩

#print axioms steel_covered_forcings_common
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
