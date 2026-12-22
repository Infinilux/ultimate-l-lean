import UltimateL_WoodinBridge
import UltimateL_WoodinSealing

/-!
# Bridge theorems connecting `theta_below_cut`, `capture_constructible`, `gap_witness`, and `TraceTests`

All theorems here are strictly internal to the ambient/cut first-order models:
no external well-foundedness, standard `ω`, or new axioms are introduced.
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

section CutTheta
variable {M : Structure.{0}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

include k in
/-- Any ambient ordinal onto which a set `r` of the cut surjects lies
strictly below the rank cut height `d.α`. -/
theorem cut_surjection_below_cut {r : K.Domain} {β f : M.Domain}
    (o : M.IsOrdinal β)
    (fn : M.IsSetFunctionFromTo I f r.val β)
    (onto : M.IsSetSurjectiveOnto I f r.val β) :
    M.mem β d.α := by
  obtain ⟨θ, ht⟩ := theta_exists Z r.val
  have lt : M.mem β θ := surjection_below_theta Z ht o fn onto
  have hlow : M.mem θ d.α := theta_below_cut Z d k ht
  exact (v_ordinal_l I d.rank).transitive θ hlow β lt

/-- For every set `r` in the cut, `Θ(r)` exists inside the cut, agrees with
the ambient `Θ(r.val)`, and lies strictly below `d.α`. -/
theorem cut_theta_eq_and_low (r : K.Domain) :
    ∃ θ : K.Domain, Theta J r θ ∧ Theta I r.val θ.val ∧ M.mem θ.val d.α := by
  obtain ⟨θ, hθ⟩ := theta_exists k r
  have hup : Theta I r.val θ.val := (cut_theta Z d k r θ).mp hθ
  exact ⟨θ, hθ, hup, theta_below_cut Z d k hup⟩

/-- A transitive set `X` onto which a set `r` of the cut surjects lies in `V_θ`
for `θ = Θ(r) < d.α`, and both `X` and the surjection graph descend to the cut. -/
theorem cut_coded_transitive_theta_bound {r : K.Domain} {X f : M.Domain}
    (tx : M.TransitiveSet X)
    (fn : M.IsSetFunctionFromTo I f r.val X)
    (onto : M.IsSetSurjectiveOnto I f r.val X) :
    ∃ θ V : M.Domain, Theta I r.val θ ∧ M.mem θ d.α ∧ V_d I θ V ∧ M.mem X V ∧
      ∃ a g : K.Domain, a.val = X ∧ g.val = f ∧ K.TransitiveSet a ∧
        K.IsSetFunctionFromTo J g r a ∧ K.IsSetSurjectiveOnto J g r a := by
  obtain ⟨θ, ht⟩ := theta_exists Z r.val
  obtain ⟨V, hV⟩ := ZF.v_exists_l I Z ht.1
  refine ⟨θ, V, ht, theta_below_cut Z d k ht, hV,
    coded_transitive_mem Z ht hV tx fn onto,
    coded_set_down Z d k tx fn onto⟩

/-- Local UB certificates on `d.X`, together with an ambient seed `T`,
descend cleanly to the cut alongside the agreeing `Θ(r) < d.α`. -/
theorem cut_theta_and_ub_local {w r g : K.Domain} {B T : M.Domain}
    (good : TopGamma (M := K) w r g)
    (sub : M.MemberSubset B r.val)
    (ub : ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := M) w.val r.val B X τ l F)
    (s : Seed (M := M) B r.val T) :
    ∃ (θ b t : K.Domain),
      Theta J r θ ∧ Theta I r.val θ.val ∧ M.mem θ.val d.α ∧
      b.val = B ∧ t.val = T ∧ K.mem b g ∧ Seed (M := K) b r t := by
  obtain ⟨θ, hθ, hup, hlow⟩ := cut_theta_eq_and_low Z d k r
  obtain ⟨b, t, rfl, rfl, seed⟩ := seed_at_cut Z d k sub s
  have bg : K.mem b g := (good b).mpr ⟨fun y h => sub y.val h, cut_ub_local Z d k ub⟩
  exact ⟨θ, b, t, hθ, hup, hlow, rfl, rfl, bg, seed⟩

end CutTheta

section ConstructibleOD
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Every constructible real is captured in `ODCapture` form by the single top
UB parameter `R`, even without assuming the Ultimate-L scheme. -/
theorem capture_constructible_od {w R Γ x : M.Domain}
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (hx : M.mem x R) (hL : L_d (M := M) x) :
    ODCapture Z R Γ x :=
  (capture_iff_od Z real hx).mp (capture_constructible Z good hL)

end ConstructibleOD

section GapAndTheta
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {R A S : V.Domain} (s : Seed (M := V) A R S)
local_alias "Y" => ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
variable (d : RankCut Y)
local_alias "K" => d.model Y
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "L" => relativeModel Z S

/-- Combine `gap_witness` with `cut_theta_eq_and_low`: any missed real in the
cut is nonconstructible, evades every bounded code in `L(B, ℝ)` for `B ∈ g`,
has an outer code below the fixed reflection rank `α`, and sits in a real space
whose `Θ(r)` agrees between `K` and `Y` below `d.α`. -/
theorem gap_witness_with_theta (k : K.Models ZFC) (gap : Gap C s d k) :
    ∃ α X, V_d (kp_pair_l (ZF.modelsKP W)) α X ∧ L.IsLimitOrdinal α ∧
      L.mem (s.real Z) X ∧ Lr_reflect_d (M := L) decode X ∧
      ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := K) v r g ∧
        (∃ θ : K.Domain,
          Theta (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l k))) r θ ∧
          Theta (kp_pair_l (ZF.modelsKP Y)) r.val θ.val ∧
          (relativeHOD Z s.transitive).mem θ.val d.α) ∧
        ∃ x, K.mem x r ∧ ¬ L_d (M := K) x ∧
          (∃ q, L.mem q α ∧ Od_eval_d (kp_pair_l (ZF.modelsKP W)) q x.val.val) ∧
          ∀ B T, K.mem B g → ∀ t : Seed (M := K) B r T,
            ∀ y : (relativeModel (ZFC.models_zf_l k) T).Domain, y.val = x →
              ¬ BoundedCode (la_model_zf_l T (ZFC.models_zf_l k) t.transitive) y := by
  obtain ⟨α, X, rank, lim, re, reflect, v, r, g, hr, hg, x, hx, nL, code, noB⟩ :=
    gap_witness C s d k gap
  obtain ⟨θ, hθ, hup, hlow⟩ := cut_theta_eq_and_low Y d (ZFC.models_zf_l k) r
  exact ⟨α, X, rank, lim, re, reflect, v, r, g, hr, hg,
    ⟨θ, hθ, hup, hlow⟩, x, hx, nL, code, noB⟩

end GapAndTheta

section SealingTheta
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "I" => pairs C
local_alias "Z" => ZFC.models_zf_l C

/-- Combining `theorem37_sc` with `Wadge.trace_theta`: in any countable model
with a supercompact cardinal and proper class of Woodins, `TraceTests` directly
produces `ThetaSeparates Z R Γ` without needing the separate `WoodinTheta` premise. -/
theorem theta_separates_of_trace_tests (h : TraceTests.{0})
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w δ R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    ThetaSeparates Z R Γ :=
  Wadge.trace_theta C cnt pc real good (theorem37_sc C h sc pc real good)

/-- Same combination yields an uncaptured real directly via `Wadge.trace_uncaptured`. -/
theorem uncaptured_of_trace_tests (h : TraceTests.{0})
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w δ R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    ∃ x, M.mem x R ∧ ¬ RealCapture Z R Γ x :=
  Wadge.trace_uncaptured C cnt pc real good (theorem37_sc C h sc pc real good)

end SealingTheta

end UltimateL.Intro.RankMarker
