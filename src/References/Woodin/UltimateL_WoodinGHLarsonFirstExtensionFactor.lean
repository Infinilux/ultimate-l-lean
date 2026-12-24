import UltimateL_WoodinGHLarsonCollapseRecover
import UltimateL_WoodinGHLarsonClassInclusion

/-! Recovering the original first-stage filter inside a full intermediate
model, then factoring the entire first extension through that model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M P : Structure.{0}}

/-- Bounded separation along the whole generic union gives the same
actual first filter in any full intermediate model containing that
union and the old condition set. -/
theorem gh_larson_first_filter_in_submodel
    (C : N.Models ZFC) (Z : M.Models ZF) (W : P.Models ZF)
    (e : FullMap N M) (j : FullMap P M) (k : FullMap N P)
    (agree : ∀ a, j.map (k.map a) = e.map a)
    {w A Ω B L : N.Domain} (data : GhLarsonClosedCH C w A Ω B L)
    {H : M.Domain} (small : M.MemberSubset H (e.map B))
    (g : Generic_d N B L B (fun p => M.mem (e.map p) H))
    {F₀ : P.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (j.map F₀) (e.map Ω) (e.map A))
    (entry : ∀ x a, Entry_d M x a (j.map F₀) ↔ ∃ p, M.mem (e.map p) H ∧
      ∃ i y, Entry_d N i y p ∧ e.map i = x ∧ e.map y = a) :
    ∃ H₀, j.map H₀ = H := by
  let B₀ := k.map B
  obtainₛ H₀,read := ⟪p ∈ B₀ | p ⊆ F₀⟫ via₀ (ZF.modelsKP W)
  have readAll := gh_larson_collapse_generic_read C Z e data g fn entry
  have good p : M.mem (e.map p) (j.map H₀) ↔ M.mem (e.map p) H := by
    rw [← agree p]
    refine (image_member_l j.map j.inj j.full).trans ((read (k.map p)).trans ?_)
    rw [agree p]
    refine ⟨?_,?_⟩
    · rintro ⟨pb,sub⟩
      exact (readAll p).mpr ⟨(image_member_l k.map k.inj k.full).mp pb,
        (agree p) ▸ (image_subset_iff_l j.map j.inj j.full).mpr sub⟩
    · intro h
      have ⟨pb,sub⟩ := (readAll p).mp h
      exact ⟨(image_member_l k.map k.inj k.full).mpr pb,
        (image_subset_iff_l j.map j.inj j.full).mp ((agree p).symm ▸ sub)⟩
  have Hsub : M.MemberSubset (j.map H₀) (e.map B) := by
    rw [← agree B]
    exact (image_subset_iff_l j.map j.inj j.full).mpr (fun p hp => ((read p).mp hp).1)
  refine ⟨H₀,Z.1.eq_of_same_members _ _ (fun p => ⟨?_,?_⟩)⟩
  · intro pH
    obtain ⟨q,_,rfl⟩ := (e.full B p).mp (Hsub p pH)
    exact (good q).mp pH
  · intro pH
    obtain ⟨q,_,rfl⟩ := (e.full B p).mp (small p pH)
    exact (good q).mpr pH

/-- A member-full class containing the compatible ground and the
actual filter contains the whole realized extension, not just its
reals or its checked names. -/
theorem gh_larson_factor_realized_extension
    (Z : M.Models ZF) (W : N.Models ZF) (V : P.Models ZF)
    (e : FullMap N M) (j : FullMap P M) (k : FullMap N P)
    (agree : ∀ a, j.map (k.map a) = e.map a)
    {B L z : N.Domain} {H : M.Domain}
    (J : FullMap (extension_l N W B L z (fun p => M.mem (e.map p) H)) M)
    (val : ∀ τ x, Qval_d N B L z (fun p => M.mem (e.map p) H) τ x →
      GhLarsonFibreValue e B τ H (J.map x))
    (contains : ∃ H₀, j.map H₀ = H) :
    ∃ i : FullMap (extension_l N W B L z (fun p => M.mem (e.map p) H)) P,
      ∀ x, j.map (i.map x) = J.map x := by
  obtain ⟨H₀,eq⟩ := contains
  refine gh_larson_full_factor J j (fun x => ?_)
  obtain ⟨τ,_,vx⟩ := value_name_l x
  have vv : GhLarsonFibreValue e B τ (j.map H₀) (J.map x) := eq.symm ▸ val τ x vx
  exact gh_larson_fibre_value_in_intermediate Z W V e j k agree vv

/-- In particular, the recovered entire union places the whole first
CH extension in the proposed intermediate class. -/
theorem gh_larson_first_extension_in_submodel
    (C : N.Models ZFC) (Z : M.Models ZF) (W : P.Models ZF)
    (e : FullMap N M) (j : FullMap P M) (k : FullMap N P)
    (agree : ∀ a, j.map (k.map a) = e.map a)
    {w A Ω B L : N.Domain} (data : GhLarsonClosedCH C w A Ω B L)
    {H : M.Domain} (small : M.MemberSubset H (e.map B))
    (g : Generic_d N B L B (fun p => M.mem (e.map p) H))
    {F₀ : P.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (j.map F₀) (e.map Ω) (e.map A))
    (entry : ∀ x a, Entry_d M x a (j.map F₀) ↔ ∃ p, M.mem (e.map p) H ∧
      ∃ i y, Entry_d N i y p ∧ e.map i = x ∧ e.map y = a)
    (J : FullMap (extension_l N (ZFC.models_zf_l C) B L B (fun p => M.mem (e.map p) H)) M)
    (val : ∀ τ x, Qval_d N B L B (fun p => M.mem (e.map p) H) τ x →
      GhLarsonFibreValue e B τ H (J.map x)) :
    ∃ i : FullMap (extension_l N (ZFC.models_zf_l C) B L B (fun p => M.mem (e.map p) H)) P,
      ∀ x, j.map (i.map x) = J.map x :=
  gh_larson_factor_realized_extension Z (ZFC.models_zf_l C) W e j k agree J val
    (gh_larson_first_filter_in_submodel C Z W e j k agree data small g fn entry)

#print axioms gh_larson_first_filter_in_submodel
#print axioms gh_larson_factor_realized_extension
#print axioms gh_larson_first_extension_in_submodel
end UltimateL.Intro.RankMarker
