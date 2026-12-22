import UltimateL_LevyCollapse
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.Model.Forcing.Collapse.NameCode
import YesMetaZFC.SetTheory.Stationary.CountableTower

/-! Build Steel's actual countable schedule *after* the outer collapse.
Its entries are checks of ground Woodin heights with all their original
bounded tower data. The new internal sequence is not an internal sequence
cofinal in the original regular inaccessible cardinal. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem steel_ground_woodin_height_set {δ : M.Domain} (lim : M.IsLimitOrdinal δ)
    (many : ∀ a, M.mem a δ → ∃ γ, M.mem γ δ ∧ M.mem a γ ∧ Woodin_d I γ) :
    ∃ A, M.IsCofinalSubset A δ ∧ ∀ γ, M.mem γ A ↔ M.mem γ δ ∧ Woodin_d I γ := by
  let ψ : Formula 1 1 := woodin_m (𝒞 := kpair_convention_l) .newest
  let φ : UnarySchema 0 := {code := Definitional.ClosedFormula.of_open ψ (woodin_closed_l _ rfl)}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => δ⟩
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ δ
  have mem (γ : M.Domain) : M.mem γ A ↔ M.mem γ δ ∧ Woodin_d I γ :=
    (sep γ).trans (and_congr Iff.rfl (by
      simp only [schema_eval,φ,Definitional.ClosedFormula.erase_of_open,ψ]
      exact woodin_sat_l I Z.1 (ρ.push γ) .newest))
  refine ⟨A,⟨lim,fun γ h => ((mem γ).mp h).1,fun x => ⟨?_,?_⟩⟩,mem⟩
  · intro hx
    obtain ⟨γ,gd,xg,woodin⟩ := many x hx
    exact ⟨γ,(mem γ).mpr ⟨gd,woodin⟩,xg⟩
  · rintro ⟨γ,gA,xg⟩
    exact lim.1.transitive γ ((mem γ).mp gA).1 x xg

theorem steel_checkpoint_stays_in_ground_rank {w δ γ V : M.Domain}
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (lt : M.mem γ δ) :
    ∃ X Q U, V_d I γ X ∧ M.mem X V ∧ M.mem Q V ∧ M.mem U V ∧
      Ct_carrier_d I w X Q ∧
      (∀ p q, Entry_d M p q U ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M:=M) p q) := by
  obtain ⟨X,xRank⟩ := ZF.v_exists_l I Z (lim.1.mem lt)
  have xV := ZF.v_mem_l I Z xRank rank lt
  obtain ⟨Q,car⟩ := ct_carrier_exists_l I Z w X
  have qV := v_subset_mem_l I rank xV (fun a ha => ((car a).mp ha).1.1)
  obtain ⟨U,order,_,rel⟩ := ct_order_exists_l Z car
  have uV := v_relation_mem_l I rank lim qV (F:=U) (fun p hp => by
    obtain ⟨x,y,xy⟩ := rel p hp
    obtain ⟨xQ,yQ,_⟩ := (order x y).mp ⟨p,xy,hp⟩
    exact ⟨x,xQ,y,yQ,xy⟩)
  exact ⟨X,Q,U,xRank,xV,qV,uV,car,order⟩

section Collapse
variable {w α B U : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B U B) (g : Generic_d M B U B G)
local_alias "E" => extension_l M Z B U B G
local_alias "ZE" => preserves_zfc_l O C g
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZE))

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any actual outer finite-sequence collapse of a budget containing δ
has a strict internal ω-cofinal enumeration of an original cofinal
Woodin catalog. Each checkpoint is an exact old ordinal with its ground
rank and ground countable-tower presentation strictly below Vδ.
No claim of Woodinhood after forcing is made. -/
theorem steel_outer_collapse_schedules_ground_woodins
    (hw : M.IsOmega w) (space : Fseq_space_d I w α B)
    (order : ∀ p q, Entry_d M p q U ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {δ A a V : M.Domain} (cof : M.IsCofinalSubset A δ) (aA : M.mem a A)
    (woodin : ∀ γ, M.mem γ A → Woodin_d I γ)
    (limit : V_d I δ V) (small : M.MemberSubset δ α) :
    ∃ e : FullMap M E, (∀ x, Gval_d M B U B G x (e.map x)) ∧
      ∃ η : E.Domain, E.IsSetFunctionFromTo J η (e.map w) (e.map A) ∧
        E.IsCofinalOrdinalSequence J η (e.map w) (e.map δ) ∧
        (∀ o, (∀ x, ¬ E.mem x o) → Rd_entry_d o (e.map a) η) ∧
        ∀ i β, Rd_entry_d i β η → ∃ γ, M.mem γ A ∧ Woodin_d I γ ∧ e.map γ = β ∧
          ∃ X Q U₀, V_d I γ X ∧ M.mem X V ∧ M.mem Q V ∧ M.mem U₀ V ∧
            Ct_carrier_d I w X Q ∧
            (∀ p q, Entry_d M p q U₀ ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M:=M) p q) := by
  let Z' := ZFC.models_zf_l ZE
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨j,checks,full,inj⟩ := check_map_l O Z g gp
  let e : FullMap M E := ⟨j,inj,full⟩
  have gg x := (gval_check_map_l O Z g gp j checks x (j x)).mpr rfl
  have size : M.CardinalLessOrEqual I A α :=
    ZF.exists_inclusionInjection Z I (fun γ h => small γ (cof.2.1 γ h))
  obtain ⟨F,fn,onto⟩ := fseq_small_enumeration_l Z O hw space order size ⟨a,aA⟩ g gp
    j inj full checks
  have count := ZFC.surjection_bound_l J ZE fn onto
  have eo := image_omega_kp_l j inj full Z (ZF.modelsKP Z') hw
  have ecof := image_cofinal_subset_l j inj full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP Z')) cof
  obtain ⟨η,funη,strict,first⟩ := ZF.cc_strict_cofinal_from_l J Z' eo ecof count (e.mem.mpr aA)
  refine ⟨e,gg,η,funη,strict,first,fun i β rb => ?_⟩
  obtain ⟨γ,ga,eq⟩ := (e.full A β).mp (funη.output_mem_of_pairMember rb)
  exact ⟨γ,ga,woodin γ ga,eq,steel_checkpoint_stays_in_ground_rank C cof.1 limit (cof.2.1 γ ga)⟩

#print axioms steel_ground_woodin_height_set
#print axioms steel_checkpoint_stays_in_ground_rank
#print axioms steel_outer_collapse_schedules_ground_woodins
end Collapse
end UltimateL.Intro.WeakCollapse
