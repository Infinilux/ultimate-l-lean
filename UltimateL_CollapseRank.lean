import UltimateL_QuotientMap
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-!
# Lemma 2.14: computing ranks inside the collapse

We use actual relative cumulative-hierarchy histories in the transitive
collapse. In particular this never assumes that the collapsed model
agrees with V[K] on the power set of any of its elements. The rank
calculation does not require KP in the model VΘ or in the collapse.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CollapseTrace

universe u
variable {M N : Structure.{u}} {B A θ : M.Domain}
    (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

theorem relative_rank_iff (lim : M.IsLimitOrdinal θ) (rank : V_d I θ A)
    {α X : M.Domain} (ha : M.mem α A) (hx : M.mem X A) :
    Vr_d A α X ↔ V_d I α X := by
  constructor
  · intro rel
    have tr := v_transitive_l _ rank
    have ord : M.IsOrdinal α := by
      obtain ⟨_, _, _, _, cert⟩ := rel
      exact (cert _ hx).1
    have lt := ZF.v_ordinal_height_l z rank ord ha
    obtain ⟨V, rV⟩ := ZF.v_exists_l I z ord
    have eq := vr_agree_l z tr hx rV (tr _ (ZF.v_mem_l I z rV rank lt)) rel
    exact eq.symm ▸ rV
  · intro rX
    have lt := ZF.v_ordinal_height_l z rank (v_ordinal_l _ rX) ha
    obtain ⟨C, F, hc, hf, read, _⟩ := vr_source_l z rank lim lt rX
    exact ⟨C, F, hc, hf, fun t _ => read t⟩

theorem height_unique {α β X : M.Domain} (ra : V_d I α X) (rb : V_d I β X) :
    α = β := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (v_ordinal_l _ ra) (v_ordinal_l _ rb)
    with h | h | h
  · exact h
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) X (ZF.v_mem_l I z ra rb h)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) X (ZF.v_mem_l I z rb ra h)).elim

section
variable {U : N.Domain}
    (nu : Nonempty {x // N.mem x U}) (na : Nonempty {x // M.mem x A})
local notation "D" => rt_model_l U nu
local notation "V" => rt_model_l A na
variable {j : (rt_model_l U nu).Domain → (rt_model_l A na).Domain}
    (pe : Pe_d (M := rt_model_l U nu) (N := rt_model_l A na) j)
    (n : N.Models ZF) (tr : N.TransitiveSet U)
    (lim : M.IsLimitOrdinal θ) (rank : V_d (kp_pair_l (ZF.modelsKP z)) θ A)

include pe n tr lim rank

theorem collapse_rank_iff (b X : (D).Domain) :
    Vr_d U b.val X.val ↔ V_d I (j b).val (j X).val := by
  let ρ : Env D 2 := ⟨Fin.cases X (fun _ => b), fun _ => b⟩
  exact (vr_sat_l (ZF.modelsKP n) tr nu ρ (.bound 1) .newest).symm.trans
    ((pe _ (v_sigma_m_freeClosed _ _ rfl rfl) ρ).trans
      ((vr_sat_l (ZF.modelsKP z) (v_transitive_l _ rank) na
        (image_env_l (M := D) (N := V) j ρ) (.bound 1) .newest).trans
        (relative_rank_iff z lim rank (j b).property (j X).property)))

theorem collapse_rank_of_height (b : (D).Domain) {W : M.Domain}
    (rW : V_d I (j b).val W) :
    ∃ X : (D).Domain, (j X).val = W ∧ Vr_d U b.val X.val := by
  let ρ : Env D 1 := ⟨fun _ => b, fun _ => b⟩
  let φ := v_sigma_m (.bound 1) (Term.newest : Term 2)
  have lt := ZF.v_ordinal_height_l z rank (v_ordinal_l _ rW) (j b).property
  let w : (V).Domain := ⟨W, ZF.v_mem_l I z rW rank lt⟩
  have sw : Formula.satisfies (image_env_l (M := D) (N := V) j ρ) (.existsE φ) := by
    rw [Formula.satisfies_exists_iff]
    exact ⟨w, (vr_sat_l (ZF.modelsKP z) (v_transitive_l _ rank) na _ (.bound 1) .newest).mpr
      ((relative_rank_iff z lim rank (j b).property w.property).mpr rW)⟩
  have out := (pe (.existsE φ) (v_sigma_m_freeClosed _ _ rfl rfl) ρ).mpr sw
  rw [Formula.satisfies_exists_iff] at out
  obtain ⟨X, hx⟩ := out
  have rel : Vr_d U b.val X.val := (vr_sat_l (ZF.modelsKP n) tr nu (ρ.push X) (.bound 1) .newest).mp hx
  exact ⟨X, ZF.v_unique_l I z ((collapse_rank_iff z nu na pe n tr lim rank b X).mp rel) rW, rel⟩

theorem collapse_height_of_rank (X : (D).Domain) {β : M.Domain}
    (rX : V_d I β (j X).val) :
    ∃ b : (D).Domain, (j b).val = β ∧ Vr_d U b.val X.val := by
  let ρ : Env D 1 := ⟨fun _ => X, fun _ => X⟩
  let φ := v_sigma_m (Term.newest : Term 2) (.bound 1)
  have ht : M.mem β A := by
    have sub := ZF.v_ordinal_subset_l I z rX
    exact v_subset_mem_l I rank (j X).property sub
  let k : (V).Domain := ⟨β, ht⟩
  have sw : Formula.satisfies (image_env_l (M := D) (N := V) j ρ) (.existsE φ) := by
    rw [Formula.satisfies_exists_iff]
    exact ⟨k, (vr_sat_l (ZF.modelsKP z) (v_transitive_l _ rank) na _ .newest (.bound 1)).mpr
      ((relative_rank_iff z lim rank k.property (j X).property).mpr rX)⟩
  have out := (pe (.existsE φ) (v_sigma_m_freeClosed _ _ rfl rfl) ρ).mpr sw
  rw [Formula.satisfies_exists_iff] at out
  obtain ⟨b, hb⟩ := out
  have rel : Vr_d U b.val X.val := (vr_sat_l (ZF.modelsKP n) tr nu (ρ.push b) .newest (.bound 1)).mp hb
  exact ⟨b, height_unique z ((collapse_rank_iff z nu na pe n tr lim rank b X).mp rel) rX, rel⟩

end

/-- When the collapsed structure comes with KP, the above actual
relative history gives the upstream internal V_d predicate. -/
theorem hierarchy_as_rank {U : N.Domain} (n : N.Models ZF) (tr : N.TransitiveSet U)
    (nu : Nonempty {x // N.mem x U}) (kp : (rt_model_l U nu).Models KP)
    (b X : (rt_model_l U nu).Domain) :
    Vr_d U b.val X.val ↔ V_d (kp_pair_l kp) b X := by
  let ρ : Env (rt_model_l U nu) 2 := ⟨Fin.cases X (fun _ => b), fun _ => b⟩
  exact (vr_sat_l (ZF.modelsKP n) tr nu ρ (.bound 1) .newest).symm.trans
    (v_sigma_sat_l kp ρ (.bound 1) .newest)

section
variable {a : Parameters M} {K : M.Domain → Prop} {e : M.Domain → N.Domain}
    {U Y C π σ d W : N.Domain}
    (h : CollapsedSide (N := N) a K e U Y C π σ d)
    (nc : Nonempty {x // N.mem x C}) (na : Nonempty {x // M.mem x a.thetaRank})
local notation "D" => rt_model_l C nc
local notation "V" => rt_model_l a.thetaRank na

include h in
theorem CollapsedSide.low_rank (n : N.Models ZF) (data : a.RankData I)
    {j : (D).Domain → (V).Domain} (pe : Pe_d (M := D) (N := V) j)
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (pw : Rd_entry_d (e a.low) W π) :
    N.mem W C ∧ ∃ b, Rd_entry_d (e a.lowHeight) b π ∧ Vr_d C b W := by
  have wc := (h.collapse.iso.function.bound_l pw).2
  let X : (D).Domain := ⟨W, wc⟩
  have low : (j X).val = a.low :=
    h.inj (h.collapse.inverse_eq (graph X) ((h.collapse.converse _ _).mpr pw))
  obtain ⟨b, hb, rel⟩ := collapse_height_of_rank z nc na pe n h.collapse.transitive
    data.thetaRegular.isLimitOrdinal data.middleRank X (low.symm ▸ data.lowRank)
  have g := (h.collapse.converse _ _).mp (graph b)
  rw [hb] at g
  exact ⟨wc,b.val,g,rel⟩

/- No KP assumption on either rank segment or collapse is used. -/
include h in
theorem CollapsedSide.lemma_2_14_rank (n : N.Models ZF) (data : a.RankData I) :
    ∃ W b, N.mem W C ∧ Rd_entry_d (e a.low) W π ∧
      Rd_entry_d (e a.lowHeight) b π ∧ Vr_d C b W := by
  let nb : Nonempty {x // N.mem x C} := ⟨⟨d,h.named_delta.1⟩⟩
  let nv : Nonempty {x // M.mem x a.thetaRank} := ⟨⟨a.delta,h.named_delta.2⟩⟩
  obtain ⟨j,pe,graph,_⟩ := h.inverse_embedding nb nv
  obtain ⟨_,W,_,_,_,_,pw,_⟩ := h.lower
  obtain ⟨wc,b,pb,rel⟩ := h.low_rank z nb nv n data pe graph pw
  exact ⟨W,b,wc,pw,pb,rel⟩

end
end UltimateL.CoveringInternal
