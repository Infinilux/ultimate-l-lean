import UltimateL_WoodinDescentHelpers

/-! Reflect the OD decoder together with the finite list of Jensen
queries. In a relative constructible universe this gives a single
Jensen layer for all OD members of a prescribed set. No ZF cut or
determinacy hypothesis is needed to construct the layer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def rankSchema : UnarySchema 1 :=
  ⟨closedₛ[v_sigma_m_freeClosed _ _ rfl rfl] v_sigma_m (.bound 1) .newest⟩

theorem od_rank_layer {α X : M.Domain} (rank : V_d I α X) : Od_d (M := M) X := by
  let ρ : Env M 1 := ⟨fun _ => α, fun _ => α⟩
  refine od_of_unique_l Z rankSchema ρ (fun _ => v_ordinal_l I rank) ?_
  intro y
  simp only [schema_read, rankSchema, v_sigma_sat_l (ZF.modelsKP Z)]
  exact ⟨fun h => ZF.v_unique_l I Z h rank, fun eq => eq.symm ▸ rank⟩

/-- Simultaneous closure supplies the actual Jensen index, rather than
postulating that an independently chosen reflecting rank is a layer. -/
theorem uniform_jensen_rank {S : M.Domain} (all : ∀ y, La_d (M := M) S y)
    (A : M.Domain) :
    ∃ β α X, Ja_d (M := M) S β X ∧ V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧
      Od_d (M := M) X ∧ ∀ x, M.mem x A →
        (Od_d (M := M) x ↔ DefinedOn (M := M) X x) := by
  obtain ⟨γ, _, _, _, _, _, bounded⟩ := uniform_rank Z A
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain ⟨p, hp⟩ := KP.exists_pair (ZF.modelsKP Z) S A
  obtain ⟨q, hq⟩ := KP.exists_pair (ZF.modelsKP Z) γ ω
  obtain ⟨B, hb⟩ := KP.exists_pair (ZF.modelsKP Z) p q
  let Φ := ja_cut_queries_l ++ lr_queries_l decode decode_closed
  obtain ⟨α, X, rank, lim, bx, close⟩ := ZF.lr_closed_layer_l I Z hw Φ B
  have tr := v_transitive_l I rank
  have px := tr B bx p ((hb p).mpr (.inl rfl))
  have qx := tr B bx q ((hb q).mpr (.inr rfl))
  have sx := tr p px S ((hp S).mpr (.inl rfl))
  have ax := tr p px A ((hp A).mpr (.inr rfl))
  have gx := tr q qx γ ((hq γ).mpr (.inl rfl))
  have wx := tr q qx ω ((hq ω).mpr (.inr rfl))
  obtain ⟨e, empty, he⟩ := hw.1.1
  obtain ⟨β, U, ju, law⟩ := ja_cut_l S (ZF.models_kpi_l Z) tr sx
    ⟨e, empty, tr ω wx e he⟩ (fun r hr => close r (List.mem_append.mpr (.inl hr)))
  obtain rfl : U = X := Z.1.eq_of_same_members U X
    (fun y => (law y).trans (and_iff_left (all y)))
  have reflect : Lr_reflect_d (M := M) decode U := by
    intro ρ hρ
    exact lr_reflect_core_l decode decode_closed
      (fun r hr => close r (List.mem_append.mpr (.inr hr)))
      ρ (ρ.push U) .newest (fun i => .bound i.succ) rfl (fun _ => rfl) hρ
  have od := od_rank_layer Z rank
  refine ⟨β, α, U, ju, rank, lim, ax, od, fun x hx => ⟨?_, od_of_level Z od⟩⟩
  intro ox
  obtain ⟨c, hc, ev⟩ := (bounded x hx).mp ox
  have low := ZF.v_ordinal_height_l Z rank (od_eval_ordinal_l I Z ev) (tr γ gx c hc)
  exact definedOn_of_uniform_witness Z rank reflect (tr A ax x hx) low ev

#print axioms od_rank_layer
#print axioms uniform_jensen_rank
end UltimateL.Intro.RankMarker
