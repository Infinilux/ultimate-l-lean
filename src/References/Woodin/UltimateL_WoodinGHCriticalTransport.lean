import UltimateL_WoodinGHCriticalFirst

/-! Elementarity transports the internally first uncountable ordinal, including every witness below it. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

/-- Arguments are omega and the ordinal. The graph quantifiers range over the current structure. -/
noncomputable def ghCriticalCut : Formula 1 2 :=
  .conj (.forallE (.neg (co_inj0_m (.bound 2) (.bound 1) .newest)))
    (Formula.forallMem (.bound 1) (.existsE (co_inj0_m (.bound 1) (.bound 2) .newest)))

theorem gh_critical_cut_closed : ghCriticalCut.FreeClosed :=
  ⟨co_inj0_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,co_inj0_m_freeClosed _ _ _ rfl rfl rfl⟩

set_option maxHeartbeats 2300000 in
theorem gh_critical_cut_read (tc : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (η : Env (rt_model_l C nc) 2) (ok : M.IsOrdinal (η.bound 1).val) :
    Formula.satisfies η ghCriticalCut ↔ GhCriticalFirst Z C (η.bound 0).val (η.bound 1).val := by
  let L := rt_model_l C nc
  have upper (e : L.Domain) :
      Formula.satisfies (η.push e) (co_inj0_m (.bound 2) (.bound 1) .newest) ↔
      M.IsSetInjectionFromTo J e.val (η.bound 1).val (η.bound 0).val :=
    (rt_model_delta_l tc nc (co_inj0_delta_l ..) (η.push e)).trans
      ((co_inj0_sat_l Z.1 _ _ _ _).trans (co_inj0_iff_l K))
  have lower (i e : L.Domain) :
      Formula.satisfies ((η.push i).push e) (co_inj0_m (.bound 1) (.bound 2) .newest) ↔
      M.IsSetInjectionFromTo J e.val i.val (η.bound 0).val :=
    (rt_model_delta_l tc nc (co_inj0_delta_l ..) ((η.push i).push e)).trans
      ((co_inj0_sat_l Z.1 _ _ _ _).trans (co_inj0_iff_l K))
  simp only [ghCriticalCut,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨no,yes⟩
    refine ⟨(η.bound 1).property,ok,fun e ec inj => no ⟨e,ec⟩ ((upper _).mpr inj),?_⟩
    intro i ik
    let j : L.Domain := ⟨i,tc _ (η.bound 1).property i ik⟩
    obtain ⟨e,h⟩ := yes j ik
    exact ⟨e.val,e.property,(lower j e).mp h⟩
  rintro ⟨_,_,no,yes⟩
  refine ⟨fun e h => no e.val e.property ((upper e).mp h),?_⟩
  intro i ik
  obtain ⟨e,ec,inj⟩ := yes i.val ik
  exact ⟨⟨e,ec⟩,(lower i _).mpr inj⟩

include hw map tt in
set_option maxHeartbeats 2400000 in
theorem gh_critical_transport (ww : Rd_entry_d w w f) (kk : Rd_entry_d κ κ' f)
    (first : GhCriticalFirst Z C w κ) : GhCriticalFirst Z T w κ' := by
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
  have wc := emb.1.1.input_mem_of_pairMember ww
  have wt := emb.1.1.output_mem_of_pairMember ww
  have kt := emb.1.1.output_mem_of_pairMember kk
  let nc : Nonempty {x // M.mem x C} := ⟨⟨w,wc⟩⟩
  let nt : Nonempty {x // M.mem x T} := ⟨⟨w,wt⟩⟩
  let η : Env (rt_model_l C nc) 2 := ⟨Fin.cases ⟨w,wc⟩ (fun _ => ⟨κ,first.1⟩),fun _ => ⟨w,wc⟩⟩
  let ρ : Env (rt_model_l T nt) 2 := ⟨Fin.cases ⟨w,wt⟩ (fun _ => ⟨κ',kt⟩),fun _ => ⟨w,wt⟩⟩
  have ok := emb.ordinal_l Z hw map.1 tt mc mt kk first.2.1
  have law := gh_hull_agree Z hw map nc nt ghCriticalCut gh_critical_cut_closed η ρ
    (Fin.cases ww (fun _ => kk))
  exact (gh_critical_cut_read Z tt nt ρ ok).mp
    (law.mp ((gh_critical_cut_read Z map.1 nc η first.2.1).mpr first))

#print axioms gh_critical_cut_closed
#print axioms gh_critical_cut_read
#print axioms gh_critical_transport
end UltimateL.Intro.RankMarker
