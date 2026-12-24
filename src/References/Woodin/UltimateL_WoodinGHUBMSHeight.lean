import UltimateL_WoodinGHUBTowerAgreement
import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Cantor

/-! Steel DMT Lemma 4.5: actual ordinal heights above the countable tower.
The collapse and the choices of representatives below are internal to the
same forcing extension, so the proof does not assume external well-foundedness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w V δ κ P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G) (hw : M.IsOmega w)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "N" => ft_structure_l Z order gen
variable (a : CountablePresentation C order gen)

include hw rank car in
theorem gh_ub_ms_height_cofinal (wk : M.mem w κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    (dκ : M.mem δ κ) (rH : V_d I κ H) {p : N.Domain} (hp : N.mem p (a.j κ)) :
    ∃ β, M.mem β κ ∧ N.mem p (a.j β) := by
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order gen (a.image κ) hp
  have dH := ZF.v_mem_l I Z rank rH dκ
  have rV := ((car r.condition).mp (gen.proper r.condition r.generic).1).1.1
  have rH' := v_transitive_l I rH V dH r.condition rV
  obtain ⟨μ,μκ,small⟩ := ZFC.inaccessible_member_small_l C hw wk reg strong rH rH'
  obtain ⟨β,βκ,bound⟩ := ZF.ord_range_bound_l I Z reg μκ small fn
  obtain ⟨q,iq,pq⟩ := ft_representative_member_l Z order gen r bound
  have pts d (gd : G d) : ∃ x, M.mem x d := by
    obtain ⟨_,_,_,_,stat⟩ := ((car d).mp (gen.proper d gd).1).1
    exact stat.2.2.1
  have same := (ft_image_eq_l Z order gen pts iq (a.image β)).mpr rfl
  rw [eq, same] at pq
  exact ⟨β,βκ,pq⟩


/-- A regular rank window exists strictly between two lower ordinals and
the inaccessible height. Its successor bound comes from Cantor's theorem. -/
private theorem windowBelow (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    {α δ : M.Domain} (dκ : M.mem δ κ) (ακ : M.mem α κ) :
    ∃ θ W μ, M.mem δ θ ∧ M.mem α θ ∧ M.IsRegularCardinal I θ ∧
      V_d I θ W ∧ M.mem μ κ ∧ M.CardinalLessOrEqual I W μ := by
  obtain ⟨ν,νκ,inf,dν,αν⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wk dκ ακ
  obtain ⟨θ,hθ⟩ := ZF.exists_hartogsNumber Z I ν
  have regθ := ZFC.hartogs_regular_l I C hw inf hθ
  have dθ := (hθ.2 δ (reg.isCardinal.1.mem dκ)).mpr dν
  have αθ := (hθ.2 α (reg.isCardinal.1.mem ακ)).mpr αν
  obtainₛ Pν,pow := ⟪𝒫(ν)⟫
  obtain ⟨η,ηκ,f,hf⟩ := ZF.strong_power_bound_l I Z strong νκ
    (ZF.exists_inclusionInjection Z I (source := ν) (fun _ hx => hx)) pow
  have no : ¬ M.mem η θ := by
    intro ηθ
    obtain ⟨g,hg⟩ := (hθ.2 η (reg.isCardinal.1.mem ηκ)).mp ηθ
    have le := ZF.exists_compositionInjection Z I hf hg
    exact (ZF.cardinalLess_powerSet Z I pow).2
      (ZF.equinumerous_of_cardinalLessOrEqual Z I (ZF.exists_singletonInjectionToPowerSet Z I pow) le)
  have θκ : M.mem θ κ := by
    rcases KP.ordinal_trichotomy_l K hθ.1 (reg.isCardinal.1.mem ηκ) with eq | lt | gt
    · exact eq.symm ▸ ηκ
    · exact reg.isCardinal.1.transitive η ηκ θ lt
    · exact (no gt).elim
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z hθ.1
  obtain ⟨μ,μκ,small⟩ := ZFC.inaccessible_level_small_l I C hw wk reg strong θκ rW
  exact ⟨θ,W,μ,dθ,αθ,regθ,rW,μκ,small⟩

include hw wd rank car in
set_option maxHeartbeats 900000 in
/-- At every inaccessible height above the Woodin height of the countable
tower, the actual internally collapsed ordinal image is the old height. -/
theorem gh_ub_ms_fixed_height (wk : M.mem w κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    (dκ : M.mem δ κ) : a.i.map (a.j κ) = a.e.map κ := by
  obtain ⟨H,rH⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨_,_,dom⟩ := ct_ordinal_dominates_l C hw wd rank car order gen
    a.e.map a.e.inj a.e.full a.ground a.i.map a.i.inj a.i.full a.copy
    reg.isCardinal.1 (a.image κ)
  apply ZE.1.eq_of_same_members (a.i.map (a.j κ)) (a.e.map κ)
  intro x
  refine ⟨?_, dom x⟩
  intro hx
  obtain ⟨p,hp,rfl⟩ := (a.i.full (a.j κ) x).mp hx
  obtain ⟨β,βκ,pβ⟩ := gh_ub_ms_height_cofinal C order gen hw rank car a wk reg strong dκ rH hp
  obtain ⟨θ,W,μ,dθ,βθ,regθ,rW,μκ,small⟩ := windowBelow C hw wk reg strong dκ βκ
  obtain ⟨eReg,below⟩ := ct_rank_height_bound_l C hw wd rank car order gen
    a.e.map a.e.inj a.e.full a.ground a.i.map a.i.inj a.i.full a.copy dθ regθ rW wk reg μκ small
  exact eReg.isCardinal.1.transitive (a.i.map (a.j β)) (below β βθ _ (a.image β)) _ (a.i.mem.mpr pβ)


include hw wd rank car in
/-- In particular any higher Woodin is an eligible fixed height. -/
theorem gh_ub_ms_fixed_height_of_woodin (dκ : M.mem δ κ)
    (wκ : Woodin_d I κ) : a.i.map (a.j κ) = a.e.map κ := by
  obtain ⟨v,_,hv,wκ,reg,strong,_,_⟩ := wκ
  have eq := hv.eq_l Z.1 hw
  subst v
  exact gh_ub_ms_fixed_height C order gen hw wd rank car a wκ reg strong dκ

include hw wd rank in
/-- The choice is made in the ground model before the tower generic or the
presentation is given, and can be made above any prescribed ordinal. -/
theorem gh_ub_ms_fixed_heights_unbounded (proper : Wd_proper_d I)
    {α : M.Domain} (oa : M.IsOrdinal α) :
    ∃ κ, M.mem α κ ∧ M.mem δ κ ∧ Woodin_d I κ ∧
      ∀ {P U : M.Domain} {G : M.Domain → Prop}
        (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
        (gen : Generic_d M P U P G),
        Ct_carrier_d I w V P → ∀ a : CountablePresentation C order gen,
          a.i.map (a.j κ) = a.e.map κ := by
  have od := v_ordinal_l I rank
  obtain ⟨κ,ακ,dκ,wκ⟩ : ∃ κ, M.mem α κ ∧ M.mem δ κ ∧ Woodin_d I κ := by
    rcases KP.ordinal_trichotomy_l K oa od with eq | lt | gt
    · obtain ⟨κ,dκ,wκ⟩ := proper δ od
      exact ⟨κ,eq.symm ▸ dκ,dκ,wκ⟩
    · obtain ⟨κ,dκ,wκ⟩ := proper δ od
      obtain ⟨_,_,_,_,reg,_,_,_⟩ := show Woodin_d I κ from wκ
      exact ⟨κ,reg.isCardinal.1.transitive δ dκ α lt,dκ,wκ⟩
    · obtain ⟨κ,ακ,wκ⟩ := proper α oa
      obtain ⟨_,_,_,_,reg,_,_,_⟩ := show Woodin_d I κ from wκ
      exact ⟨κ,ακ,reg.isCardinal.1.transitive α ακ δ gt,wκ⟩
  exact ⟨κ,ακ,dκ,wκ,fun order gen car a =>
    gh_ub_ms_fixed_height_of_woodin C order gen hw wd rank car a dκ wκ⟩

#print axioms gh_ub_ms_height_cofinal
#print axioms gh_ub_ms_fixed_height
#print axioms gh_ub_ms_fixed_height_of_woodin
#print axioms gh_ub_ms_fixed_heights_unbounded
end UltimateL.Intro.RankMarker
