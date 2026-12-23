import UltimateL_WoodinGHNamedTreePositive

/-! A single uniform family of initial segments in the *large* trace model
suffices. No small seed is expected to know all its stages in advance. Its
assembled projection is in Γ by the actual trace equality; now one takes
that projection itself as the parameter of a small seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- Assemble the *union of the nodes*, not the union of the projections
(branches need not have been contained in individual stages). -/
theorem gh_uniform_stage_nodes_in_seed {A R S T : M.Domain} (t : Seed (M:=M) A R S)
    {i B f : (relativeModel Z S).Domain}
    (fn : (relativeModel Z S).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z t.transitive))) f i B)
    (nodes : ∀ v, M.mem v T ↔ ∃ j U, M.mem j i.val ∧ Rd_entry_d j U f.val ∧ M.mem v U) :
    La_d S T := by
  let W := la_model_zf_l S Z t.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let L := relativeModel Z S
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  obtain ⟨H,ran⟩ := ZF.exists_range_of_setFunction W J fn.1 fn.2.1
  obtainₛ U,un := ⟪⋃H⟫ using J
  suffices eq : U.val=T from eq ▸ U.property
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro yU
    obtain ⟨a,au,rfl⟩ := (e.full U y).mp yU
    obtain ⟨V,vh,av⟩ := (un a).mp au
    obtain ⟨j,jV⟩ := (ran V).mp vh
    exact (nodes a.val).mpr ⟨e.map j,e.map V,e.mem.mpr (fn.input_mem_of_pairMember jV),
      (edge j V f).mp jV,e.mem.mpr av⟩
  · intro yt
    obtain ⟨j,V,ji,jV,yv⟩ := (nodes y).mp yt
    obtain ⟨q,qi,rfl⟩ := (e.full i j).mp ji
    obtain ⟨D,_,qD⟩ := fn.2.2 q qi
    have ff := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
    obtain rfl : V=e.map D := ff.1.2 _ _ _ jV ((edge q D f).mp qD)
    obtain ⟨a,ad,rfl⟩ := (e.full D y).mp yv
    exact e.mem.mpr ((un a).mpr ⟨D,(ran D).mpr ⟨q,qD⟩,ad⟩)

theorem gh_trace_stage_tree_fixed (C : M.Models ZFC) {w R Γ x E S α Q F T : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u)) (er : M.MemberSubset E R)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct (pairs C) Q w α)
    (fs : Fseq_space_d (pairs C) w Q F) (tree : Tree_d (M:=M) F T)
    (proj : ∀ y, M.mem y R → (Tp_projection_d (pairs C) w w Q F T y ↔ M.mem y E))
    (t : Seed (M:=M) Γ R S) {i B f : (relativeModel (ZFC.models_zf_l C) S).Domain}
    (fn : (relativeModel (ZFC.models_zf_l C) S).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (la_model_zf_l S (ZFC.models_zf_l C) t.transitive))) f i B)
    (nodes : ∀ v, M.mem v T ↔ ∃ j U, M.mem j i.val ∧ Rd_entry_d j U f.val ∧ M.mem v U) :
    GhFixedPass C w R x := by
  let W := ZFC.models_zf_l C
  have named := gh_uniform_stage_nodes_in_seed W t fn nodes
  have es := gh_named_ordinal_projection_in_seed W real t op prod fs tree named er proj
  obtain ⟨a,U,pa,tc,law⟩ := trace
  have tu : Seed (M:=M) Γ R U := ⟨a,fun z => (pa z).trans or_comm,tc⟩
  have eq := t.unique W tu
  have eg := (law E).mpr ⟨er,eq ▸ es⟩
  obtain ⟨V,s⟩ := seed_exists W E R
  apply gh_fixed_of_capture C real top ⟨a,U,pa,tc,law⟩ xr
  exact (capture_iff_od W real xr).mpr ⟨E,V,eg,s,
    gh_sigma_singleton_in_seed W real s xr ord p uniq er yes (s.contains_left W)⟩

#print axioms gh_uniform_stage_nodes_in_seed
#print axioms gh_trace_stage_tree_fixed
end UltimateL.Intro.RankMarker
