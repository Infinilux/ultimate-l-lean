import UltimateL_WoodinSteelExactCommonComplement
/-! Realizing common-probe budget data in an actual strength window,
prior to quantifying over the small forcings. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def nativeInclusion {Y : M.Domain} (tr : M.TransitiveSet Y) (ne : Nonempty {x // M.mem x Y}) :
    FullMap (rt_model_l Y ne) M :=
  ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a v =>
    ⟨fun h => ⟨⟨v,tr a.val a.property v h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

include Z in
/-- Every subset of every ordinal in the covered rank is already in the
target. This is stronger than countable closure and gives the actual
small-forcing subset-cover premise simultaneously at all smaller budgets. -/
theorem steel_native_rank_budget {w κ L X R A V Y S B i κ' : M.Domain}
    (rL : V_d I L V) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') :
    let ne : Nonempty {a // M.mem a Y} := ⟨⟨w,strong.omega_mem⟩⟩
    let d := nativeInclusion strong.transitive ne
    (∀ y, M.mem y Y ↔ ∃ a, d.map a = y) ∧
    ∀ μ, M.mem μ L → ∃ b, d.map b = μ ∧ SubsetCover d b := by
  intro ne d
  refine ⟨fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,eq⟩ => eq ▸ a.property⟩,?_⟩
  intro μ below
  have μV := ZF.v_ordinal_mem_l I Z rL below
  refine ⟨⟨μ,strong.cover μ μV⟩,rfl,?_⟩
  intro t sub
  exact ⟨⟨t,strong.cover t (v_subset_mem_l I rL μV sub)⟩,rfl⟩

include Z in
/-- The full native pool is literally i(pool) from the actual strength
graph. It contains the pointwise pool, and is κ'-complete in its own
model; no such completeness is needed in the ambient. -/
theorem steel_native_actual_pool {w δ κ L X R A V Y S B i κ' pool U : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (wδ : M.mem w δ) (κδ : M.mem κ δ) (good : CompletePool (M:=M) w κ pool)
    (pointwise : ∀ b, M.mem b U ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b i) :
    let ne : Nonempty {a // M.mem a Y} := ⟨⟨w,strong.omega_mem⟩⟩
    let N := rt_model_l Y ne
    let d := nativeInclusion strong.transitive ne
    ∃ (ω p u : N.Domain), d.map ω = w ∧ d.map p = κ' ∧ Rd_entry_d pool (d.map u) i ∧
      M.MemberSubset U (d.map u) ∧ Rq_complete_pool_d ω p p u := by
  intro ne N d
  let tr := v_transitive_l I rank
  let ty := strong.transitive
  let emb := strong.embedding
  let crit := strong.critical
  have wκ := ed_critical_omega_l I Z hw emb tr ty crit
  have iw := crit.fixed w wκ
  obtain ⟨_,_,sm,dm,em,src,tgt⟩ := strong.models
  let fn := em.1.1
  let nx : Nonempty {a // M.mem a X} := ⟨⟨w,fn.input_mem_of_pairMember iw⟩⟩
  let C₀ := rt_model_l X nx
  let Z₀ := ZFC.models_zf_l (src.membership_l I Z hw sm nx)
  let Z₁ := ZFC.models_zf_l (tgt.membership_l I Z hw dm ne)
  let j₀ := nativeInclusion tr nx
  let w₀ : C₀.Domain := ⟨w,fn.input_mem_of_pairMember iw⟩
  let p₀ : C₀.Domain := ⟨κ,fn.input_mem_of_pairMember crit.image⟩
  let u₀ : C₀.Domain := ⟨pool,complete_pool_rank Z hw wδ lim rank κδ good⟩
  have old := native_pool_rows_of_outer Z₀ Z j₀ (rt_omega_l tr nx Z.1 w₀ hw) (κ:=p₀) (U:=u₀)
    (fun a h => (good a).mp h)
  let f (a : C₀.Domain) := Classical.choose (fn.2.2 a.val a.property)
  have row (a : C₀.Domain) := Classical.choose_spec (fn.2.2 a.val a.property)
  let j (a : C₀.Domain) : N.Domain := ⟨f a,(row a).1⟩
  have loc (a : C₀.Domain) : Rd_entry_d a.val (j a).val i := (row a).2
  have el : Elementary j := by
    intro n φ closed ξ
    let η := image_env_l j ξ
    exact spred_source_l I Z hw emb nx ne φ closed ξ η (fun k => loc (ξ.bound k))
  refine ⟨j w₀,j p₀,j u₀,fn.1.2 _ _ _ (loc w₀) iw,fn.1.2 _ _ _ (loc p₀) crit.image,loc u₀,?_,
    elementary_native_pool_rows Z₀ Z₁ el old⟩
  rintro v hv
  obtain ⟨a,au,av⟩ := (pointwise v).mp hv
  exact (ed_member_l I Z hw emb tr ty av (loc u₀)).mp au

include Z in
/-- Choose a single native chart, cardinal and label alphabet with ample
budget for the ordinary word space. They do not depend on a real,
probe forcing, or enumeration of the pointwise image. -/
theorem steel_native_chart_budget (CM : M.Models ZFC) {w P U : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal P) (wp : M.mem w P)
    (pool : Rq_complete_pool_d w P P U) (A : M.Domain) :
    ∃ θ β C J Λ zero, M.IsCardinal I θ ∧ M.mem P θ ∧ M.mem β θ ∧ M.CardinalLessOrEqual I A β ∧
      Rq_pool_quotients_d Z w P θ U C J ∧ M.IsOrdinal Λ ∧ M.mem zero Λ ∧
      ∀ u a, Rq_label_bound_d J u a → M.mem a Λ := by
  let K := ZF.modelsKP Z
  obtain ⟨β,hβ⟩ := ZFC.cardinal_rep_l I CM A
  obtain ⟨g,gb⟩ := hβ.2.symm Z I
  obtain ⟨θ,card,pθ,βθ⟩ : ∃ θ, M.IsCardinal I θ ∧ M.mem P θ ∧ M.mem β θ := by
    rcases ord.trichotomy Z.1 hβ.1.1 (KP.difference_exists_d K) (KP.intersection_exists_d K P β) with eq | lt | gt
    · obtain ⟨θ,card,pθ⟩ := ZF.exists_cardinalAbove Z I ord
      exact ⟨θ,card,pθ,Z.1.eq_of_same_members P β eq ▸ pθ⟩
    · obtain ⟨θ,card,βθ⟩ := ZF.exists_cardinalAbove Z I hβ.1.1
      exact ⟨θ,card,card.1.transitive β βθ P lt,βθ⟩
    · obtain ⟨θ,card,pθ⟩ := ZF.exists_cardinalAbove Z I ord
      exact ⟨θ,card,pθ,card.1.transitive P pθ β gt⟩
  obtain ⟨C,J,chart⟩ := rq_pool_quotients_l Z CM hw card.1 ⟨P,pθ⟩ (pool.countably_complete_l wp)
  obtain ⟨Λ,oΛ,sΛ,rng⟩ := rq_label_alphabet_l Z CM card.1 chart
  exact ⟨θ,β,C,J,Λ,P,card,pθ,βθ,⟨g,gb.1⟩,chart,oΛ,sΛ P pθ,rng⟩

#print axioms steel_native_rank_budget
#print axioms steel_native_actual_pool
#print axioms steel_native_chart_budget
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
