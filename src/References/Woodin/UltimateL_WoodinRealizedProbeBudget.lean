import UltimateL_CommonOuter
import UltimateL_WoodinProbeBudget
import UltimateL_WoodinCriticalStageJoin
import UltimateL_WoodinCommonTail

/-! # Subset closure of the actual seed realization, before the tail

For the very same fine seed, realize the elementary image rank V_{j(θ)}
back in the ordinary ground.  At the *copied* probe budget c(μ), not at
j(μ), this realization maps onto every actual ground subset of μ.
The rank index θ must be large enough for μ itself.  In particular the
argument does not require μ < δ, nor assume that forcing a new tail on
only one side would preserve this closure.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CoveringInternal UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ θ T S U : M.Domain} (m : FineNormal I δ T S U)
local_alias "N" => nu_structure_l I m.ultra.1 Z
local_alias "CN" => nu_models_zfc_l C m.ultra
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

/-- A single realized ground map, not a new rank for each subset or
each forcing. Every point x of the seed index has a literal preimage
c(x) in the elementary image rank, which in turn supplies its subset
closure at every copied budget. The condition Vδ ∈ T and μ ∈ T play
different roles; even an ordinal μ ≥ δ can be admitted. -/
theorem fine_seed_realized_budget_cover
    (high : UnboundedInaccessibles C) (sc : UltimateL.Intro.SupercompactAt I δ)
    {j : M.Domain → (N).Domain} {s : (N).Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (images : ∀ x, Nu_image_d I m.ultra.1 x (j x))
    (rank : V_d I θ T) (lim : M.IsLimitOrdinal θ)
    {V : M.Domain} (crit : V_d I δ V) (vt : M.mem V T)
    (nT : Nonempty {x // (N).mem x (j T)}) :
    let A := rt_model_l (j T) nT
    ∃ W π σ c, ∃ _cut : CutCopy M (N) T j s W π σ c,
      ∃ a : FullMap A M,
        (∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x) ∧
        ∀ μ, M.mem μ T → ∃ b : A.Domain, b.val = c μ ∧ a.map b = μ ∧
          SetCoveredStage a b ∧ (M.IsOrdinal μ → (N).mem b.val (j δ)) := by
  intro A
  obtain ⟨W,π,σ,c,cut,_,X,_,_,_,tX,tr,_,wX,_,nt,_,_,k,_,_,_,_,_,_,fixed⟩ :=
    fine_seed_actual_shared_interval C m high sc seed images (v_transitive_l I rank)
  have jt := Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rank
  have tt := v_transitive_l J jt
  have jv := Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) crit
  have vj : (N).mem (j V) (j T) := (Elementary.mem seed.el V T).mpr vt
  have tj : (N).mem (j T) (j X) := (Elementary.mem seed.el T X).mpr tX
  let K := rt_model_l (j X) nt
  let inc : FullMap A K := actual_image_rank_inclusion nT nt tj tt tr
  let a : FullMap A M := inc.composed k
  let D : K.Domain := ⟨j T,tj⟩
  have rng (y : K.Domain) : K.mem y D ↔ ∃ x : A.Domain, inc.map x = y :=
    actual_image_rank_range nT nt tj tt tr y
  have range (y : M.Domain) : M.mem y (k.map D) ↔ ∃ x : A.Domain, a.map x = y := by
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := (k.full D y).mp hy
      obtain ⟨x,rfl⟩ := (rng z).mp hz
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact k.mem.mpr ((rng (inc.map x)).mpr ⟨x,rfl⟩)
  have into (x : M.Domain) (xt : M.mem x T) : (N).mem (c x) (j T) :=
    tt _ vj _ (copied_packet_below_moved_rank C seed cut sc rank lim jv xt)
  let cp (x : M.Domain) (xt : M.mem x T) : A.Domain := ⟨c x,into x xt⟩
  have fix (x : M.Domain) (xt : M.mem x T) : a.map (cp x xt) = x := fixed x xt
  refine ⟨W,π,σ,c,cut,a,fun x xt => ⟨cp x xt,rfl,fix x xt⟩,?_⟩
  intro μ μT
  refine ⟨cp μ μT,rfl,fix μ μT,⟨⟨k.map D,range⟩,?_⟩,fun oμ => cut.bound seed sc rank μT oμ⟩
  intro y sub
  have yT := v_subset_mem_l I rank μT (show M.MemberSubset y μ from (fix μ μT) ▸ sub)
  exact ⟨cp y yT,fix y yT⟩


section SharedExtension

variable {A : Structure.{u}} (ZA : A.Models ZF)
variable (a : FullMap A M) {b ω P R z : A.Domain}
variable (O : Cond_order_d A P R z) {G : M.Domain → Prop}
    (gen : Generic_d M (a.map P) (a.map R) (a.map z) G)
local_alias "L" => extension_l A ZA P R z (G ∘ a.map)
local_alias "E" => extension_l M Z (a.map P) (a.map R) (a.map z) G

include O gen in
/-- Under a genuinely shared first forcing the realized ground budget
remains covered. A particular outer probe name in T is pulled back with
its *original* value, not a new probe guessed from a cardinality bound.
Thus the carrier and order of a later named probe can both be pulled
back along this single map. This does not assert a collapse factors as
a prescribed product. -/
theorem realized_budget_named_probe_lift {η D : M.Domain}
    (rank : V_d I η D) (lim : M.IsLimitOrdinal η)
    (hit : ∀ x, M.mem x D → ∃ s, a.map s = x) (stage : SetCoveredStage a b)
    (hw : A.IsOmega ω) (budget : A.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZA)) ω b)
    (size : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) P b)
    (j : A.Domain → L.Domain) (jg : ∀ x, Gval_d A P R z (G ∘ a.map) x (j x))
    (k : M.Domain → E.Domain)
    (kg : ∀ x, Gval_d M (a.map P) (a.map R) (a.map z) G x (k x)) :
    ∃ i : FullMap L E, SetCoveredStage i (j b) ∧
      (∀ x, i.map (j x) = k (a.map x)) ∧
      ∀ t, M.mem t D → ∀ v, Qval_d M (a.map P) (a.map R) (a.map z) G t v →
        ∃ (τ : A.Domain) (u : L.Domain), a.map τ = t ∧
          Qval_d A P R z (G ∘ a.map) τ u ∧ i.map u = v := by
  obtain ⟨W,ran⟩ := stage.setRange
  obtain ⟨i,Y,range,comm,vals⟩ := common_set_lift_of_set_range ZA Z a O gen ran j jg k kg
  obtain ⟨f,idb⟩ := Structure.Equinumerous.refl ZA (kp_pair_l (ZF.modelsKP ZA)) b
  have cov := common_small_subsetCover ZA Z a O gen stage.cover hw budget size
    ⟨f,idb.1⟩ j jg k kg i comm
  refine ⟨i,⟨⟨Y,range⟩,cov⟩,comm,?_⟩
  intro t tD v vt
  obtain ⟨τ,rfl⟩ := hit t tD
  obtain ⟨S,sD,tS,supp⟩ := np_small_support_l Z rank lim tD (qval_name_l vt)
  obtain ⟨S₀,rfl⟩ := hit S sD
  have name : Name_d A P τ :=
    ⟨S₀,a.mem.mp tS,(image_supp_l (ZF.modelsKP ZA) Z.1 a.map a.inj a.full).mpr supp⟩
  obtain ⟨u,uv⟩ := name_value_l (R:=R) (z:=z) (U:=G ∘ a.map) name
  exact ⟨τ,u,rfl,uv,qval_unique_l (vals τ u uv) vt⟩

end SharedExtension

#print axioms realized_budget_named_probe_lift

#print axioms fine_seed_realized_budget_cover
end UltimateL.Intro.WeakCollapse
