import UltimateL_WoodinGHFlip

/-! Assigning an internal time slot to each finite real word.
Each word occurs arbitrarily late, by cardinality inside the model.
The schedule is obtained in HOD and transported to the ambient model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω I B d s n : M.Domain} (hw : M.IsOmega ω)
    (index : Fseq_space_d J ω ω I)

set_predicate GhSlot / ghSlot_m (ω d s i) in M :=
  ⟪∃ j ∈ ω, ∃ p, kpair0_sat_l(p,s,j) ∧ rd_entry0_sat_l(p,i,d)⟫

include Z hw index in
theorem gh_slots :
    ∃ d, Od_d d ∧
      (∀ i s t, GhSlot ω d s i → GhSlot ω d t i → s = t) ∧
      ∀ s, M.mem s I → ∀ n, M.mem n ω → ∃ i, M.mem i ω ∧ M.MemberSubset n i ∧ GhSlot ω d s i := by
  let e := ghHodIncl Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let J' := kp_pair_l (ZF.modelsKP W)
  obtain ⟨w,ow⟩ := ZF.exists_omega W
  have same : e.map w = ω := (image_omega_kp_l e.map e.inj e.full W K ow).eq_l Z.1 hw
  obtain ⟨X,words⟩ := ZF.fseq_space_exists_l J' W ow w
  have up := image_fseq_l W Z e.map e.inj e.full ow (image_omega_kp_l e.map e.inj e.full W K ow) words
  rw [same] at up
  have eq := Z.1.eq_of_same_members _ _ fun t => (up t).trans (index t).symm
  obtain ⟨Y,pair⟩ := ZF.exists_cartesianProduct W J' X w
  obtainₛ f,id' := ⟪idₛ(w)⟫ using J'
  obtain ⟨a,ai⟩ := ZF.countable_product_l J' W ow
    (ZF.countable_fseq_l J' W ow ⟨f,id'.1⟩ words) ⟨f,id'.1⟩ pair
  have inj : M.IsSetInjectionFromTo J (e.map a) (e.map Y) (e.map w) := image_injection_l e.map e.inj e.full ai
  have prod : M.IsCartesianProduct J (e.map Y) (e.map X) (e.map w) := image_product_l e.map e.inj e.full pair
  rw [eq,same] at prod
  rw [same] at inj
  refine ⟨e.map a,hod_od_l a.property,?_,?_⟩
  · rintro i s t ⟨j,_,p,pj,pi⟩ ⟨k,_,q,qk,qi⟩
    obtain rfl := inj.2 p q i pi qi
    exact (kpair_injective_l M pj qk).1
  intro s si n nw
  apply Classical.byContradiction
  intro no
  apply ZF.cardinal_not_le_member_l J Z (ZF.omega_cardinal_l J Z hw) nw
  let a' := e.map a
  obtainₛ (point) g,gf,read := ⟪j ∈ ω ↦ i ∈ n | ∃ p, kpair0_sat_l(p,s,j) ∧ rd_entry0_sat_l(p,i,a')⟫ using J
  case value =>
    intro j jw
    obtain ⟨p,pj⟩ := J.total s j
    obtain ⟨i,iw,pi⟩ := inj.1.2.2 p ((prod p).mpr ⟨s,si,j,jw,pj⟩)
    have lt : M.mem i n := by
      rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem iw) with h|h|h
      · exact (no ⟨i,iw,h ▸ (show M.MemberSubset n n from fun _ z => z),j,jw,p,pj,pi⟩).elim
      · exact (no ⟨i,iw,((hw.isOrdinal K).mem iw).transitive.memberSubset h,j,jw,p,pj,pi⟩).elim
      · exact h
    refine ⟨i,lt,⟨p,pj,pi⟩,?_⟩
    rintro y ⟨q,qj,qy⟩
    obtain rfl := kpair_unique_l M Z.1 pj qj
    exact inj.1.1.2 _ _ _ pi qy
  refine ⟨g,gf,?_⟩
  intro j k i ji ki
  obtain ⟨_,p,pj,pi⟩ := (read j i).mp ji
  obtain ⟨_,q,qk,qi⟩ := (read k i).mp ki
  obtain rfl := inj.2 p q i pi qi
  exact (kpair_injective_l M pj qk).2


set_predicate GhSlotValid / ghSlotValid_m (ω d i t) in M :=
  ⟪GhSlot(ω,d,t,i) ∧ ∃ k ∈ ω, k ⊆ i ∧ Fn0_d(k,ω,t)⟫

set_predicate GhSlotValue / ghSlotValue_m (ω d i t) in M :=
  ⟪GhSlotValid(ω,d,i,t) ∨ ((∀ u, ¬ GhSlotValid(ω,d,i,u)) ∧ ∀ z, ¬ z ∈ t)⟫

def GhSchedule (ω L : M.Domain) : Prop :=
  (∀ i, M.mem i ω → ∃ t, Rd_entry_d i t L) ∧
  (∀ i t u, Rd_entry_d i t L → Rd_entry_d i u L → t = u) ∧
  (∀ i t, Rd_entry_d i t L → ∃ k, M.mem k ω ∧ M.MemberSubset k i ∧ Fn0_d k ω t) ∧
  ∀ k t, M.mem k ω → Fn0_d k ω t → ∃ i, M.mem i ω ∧ Rd_entry_d i t L

include Z hw in
theorem gh_schedule : ∃ L, Od_d L ∧ GhSchedule (M := M) ω L := by
  obtain ⟨I₀,sp⟩ := ZF.fseq_space_exists_l J Z hw ω
  obtain ⟨d,od,uniq,late⟩ := gh_slots Z hw sp
  let φ : BinarySchema 2 := ⟨closedₛ ghSlotValue_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [ω,d].get i,fun _ => ω⟩
  have sat i t : φ.denote ρ i t ↔ GhSlotValue ω d i t := by
    simp only [φ,schema_read,ghSlotValue_sat_l Z.1]
    rfl
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  obtain ⟨o,empty,ow'⟩ := hw.1.1
  have total i (_ : M.mem i ω) : ∃ t, GhSlotValue ω d i t := by
    by_cases h : ∃ t, GhSlotValid ω d i t
    · obtain ⟨t,v⟩ := h
      exact ⟨t,.inl v⟩
    · exact ⟨o,.inr ⟨fun t a => h ⟨t,a⟩,empty⟩⟩
  have single i (_ : M.mem i ω) t u (a : GhSlotValue ω d i t) (b : GhSlotValue ω d i u) : t = u := by
    rcases a with a|a <;> rcases b with b|b
    · exact uniq i t u a.1 b.1
    · exact (b.1 t a).elim
    · exact (a.1 u b).elim
    · exact Z.1.eq_of_same_members _ _ fun z => ⟨fun h => (a.2 z h).elim,fun h => (b.2 z h).elim⟩
  obtain ⟨B,L,lf,ol,read⟩ := gh_table Z φ hw ρ _ sat ow
    (Fin.cases ow (Fin.cases od (fun j => j.elim0))) total single
  refine ⟨L,ol,fun i iw => ?_,(fn0_function_l K lf).1.2,?_,?_⟩
  · obtain ⟨t,_,it⟩ := lf.2.1 i iw
    exact ⟨t,it⟩
  · intro i t it
    rcases ((read i t).mp it).2 with v|v
    · exact v.2
    · obtain rfl := Z.1.eq_of_same_members o t fun z => ⟨fun h => (empty z h).elim,fun h => (v.2 z h).elim⟩
      exact ⟨o,ow',fun z h => (empty z h).elim,gh_empty_word empty ω⟩
  · intro k t kw tf
    obtain ⟨i,iw,ki,a⟩ := late t ((sp t).mpr ⟨k,kw,fn0_function_l K tf⟩) k kw
    exact ⟨i,iw,(read i t).mpr ⟨iw,.inl ⟨a,k,kw,ki,tf⟩⟩⟩

#print axioms gh_slots
#print axioms gh_schedule
end UltimateL.Intro.RankMarker
