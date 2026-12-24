import UltimateL_WoodinSteelSharpTraceReals
/-! Steel DMT 6.4 Case 2, note 15: the outer measure gives an actual
nontrivial elementary embedding on the WHOLE source L(C,R), including
all named reals. The target here is its literal raw ultrapower, not a
claimed collapse or a non-circular certificate of iterability. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 2100000 in
theorem whole_marked_trace_embedding {w R C S θ κ : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (th : Theta J R θ) (ok : N.IsOrdinal κ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q) (tk : N.mem θ κ)
    (ultra : Maximal_d (ℳ:=M) (e.map κ) U) (np : Ed_nonprincipal_d (M:=M) U)
    (cc : Ed_complete_d (M:=M) (e.map κ) (e.map κ) U) :
    let hU := trace_filter W Z e ultra
    let P := nu_pred_structure_l J hU W
    P.Models ZF ∧ ∃ j : N.Domain → P.Domain, (∀ x, Nu_pred_image_d J hU x (j x)) ∧
      Function.Injective j ∧
      (∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env N n) (τ : Env P n),
        (∀ i, τ.bound i = j (ρ.bound i)) → (Formula.satisfies τ φ ↔ Formula.satisfies ρ φ)) ∧
      (∀ A, N.MemberSubset A R → ∀ a, P.mem a (j A) ↔ ∃ x, N.mem x A ∧ j x = a) ∧
      ∃ a, P.mem a (j κ) ∧ ∀ i, N.mem i κ → j i ≠ a := by
  let hU := trace_filter W Z e ultra
  let P := nu_pred_structure_l J hU W
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet W R
  have semi := unary_wadge_semilinearity_of_ad W real ad
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima W real semi pow (minimum Q pow)
  obtain rfl := gh_union_ranked_theta W real th rw semi
  have rows := trace_real_rows W Z e real th ok rw tk ultra cc
  have choice : TraceChoice W κ (fun a => M.mem (e.map a) U) := trace_almost_choice W real cr seed whole rows
  let j (x : N.Domain) : P.Domain := Classical.choose (nu_pred_image_total_l J hU W x)
  have im x : Nu_pred_image_d J hU x (j x) := Classical.choose_spec (nu_pred_image_total_l J hU W x)
  refine ⟨trace_models_zf W hU choice,j,im,fun {x y} h => (nu_pred_image_eq_l J hU (im x) (im y)).mp h,
    fun φ closed ρ τ same => trace_elementary W hU choice φ closed ρ τ (fun i => (same i).symm ▸ im (ρ.bound i)),?_,?_⟩
  · intro A ar a
    rw [trace_real_set_members W hU rows ar (im A) a]
    apply exists_congr
    intro x
    exact and_congr_right (fun _ => ⟨fun ha => (nu_pred_image_eq_l J hU (im x) ha).mpr rfl,
      fun eq => eq ▸ im x⟩)
  · have np' (i D : N.Domain) (single : ∀ x, N.mem x D ↔ x=i) :
        ¬ M.mem (e.map D) U := by
      apply np (e.map i) (e.map D)
      intro y
      constructor
      · intro yd
        obtain ⟨x,xd,rfl⟩ := (e.full D y).mp yd
        exact congrArg e.map ((single x).mp xd)
      · rintro rfl
        exact e.mem.mpr ((single i).mpr rfl)
    obtain ⟨a,ak,miss⟩ := trace_critical_seed W hU np' (im κ)
    exact ⟨a,ak,fun i ik eq => miss i ik (eq ▸ im i)⟩

#print axioms whole_marked_trace_embedding
end UltimateL.Intro.RankMarker.SteelCaseTwo
