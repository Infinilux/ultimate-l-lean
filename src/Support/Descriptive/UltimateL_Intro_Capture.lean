import UltimateL_Intro_RelativeCode

/-!
# Recovering real codes inside L(Γ,ℝ)

Given a family Γ, suppose that Θ separates the *domains* of the
L(A,ℝ) for A in Γ.  For a real x captured in one of the HODs,
its local OD code and that model's Θ determine x in any inner model
containing Γ and ℝ.  The two descriptive set-theoretic inputs
themselves are not consequences of this file.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- Only the equal-Θ case of the comparison is needed. -/
def ThetaSeparates (Z : M.Models ZF) (R Γ : M.Domain) : Prop :=
  ∀ {A B S T θ : M.Domain}, M.mem A Γ → M.mem B Γ →
    ∀ (a : Seed (M := M) A R S) (b : Seed (M := M) B R T),
      ThetaAt Z a θ → ThetaAt Z b θ → ∀ y, La_d S y ↔ La_d T y

/-- Pointwise capture allows A to depend on x. -/
def RealCapture (Z : M.Models ZF) (R Γ x : M.Domain) : Prop :=
  ∃ A S, M.mem A Γ ∧ ∃ h : Seed (M := M) A R S,
    ∃ z : (relativeHOD Z h.transitive).Domain, z.val.val = x

namespace RelativeCode
variable (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {ρ : Env N 2} {p x R Γ A T : N.Domain}

include ZN inner in
theorem read_local {B S : M.Domain} (h : Seed (M := M) B (e R) S)
    (eq : ∀ y, La_d S y ↔ La_d (e T) y)
    {β c z : (relativeModel Z S).Domain}
    (hβ : β.val = e (ρ.bound 1)) (hc : c.val = e (ρ.bound 0)) (hz : z.val = e x) :
    Local ρ p x R Γ A T ↔
      Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z h.transitive))) (h.real Z) β ∧
      Od_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z h.transitive))) c z := by
  obtain ⟨f, cls, comm⟩ := nested_jensen Z ZN inner h.transitive T eq
  exact local_iff (la_model_zf_l S Z h.transitive) cls
    (inner.inj (comm (h.real Z))) (inner.inj ((comm β).trans hβ))
    (inner.inj ((comm c).trans hc)) (inner.inj ((comm z).trans hz))

include inner in
theorem read_theta (h : Seed (M := N) A R T)
    (ord : ∀ i, M.IsOrdinal (e (ρ.bound i))) (mem : N.mem x R)
    (raw : Local ρ p x R Γ A T) :
    ThetaAt Z (h.image Z ZN inner) (e (ρ.bound 1)) := by
  have b := h.image Z ZN inner
  have j := la_inner_l Z b.transitive
  obtain ⟨β,hβ⟩ := j.ord _ (ord 1)
  obtain ⟨c,hc⟩ := j.ord _ (ord 0)
  obtain ⟨z,_,hz⟩ := (j.full (b.real Z) (e x)).mp ((inner.full _ _).mpr ⟨x, mem, rfl⟩)
  exact ⟨β,hβ,((read_local Z ZN inner b (fun _ => Iff.rfl) hβ hc hz).mp raw).1⟩


include ZN inner in
theorem ob_of_capture (hp : KPair_d N p R Γ) (hx : N.mem x R)
    (sep : ThetaSeparates Z (e R) (e Γ)) (cap : RealCapture Z (e R) (e Γ) (e x)) :
    Ob_d p x := by
  obtain ⟨B,S,hB,b,z,hz⟩ := cap
  let W := la_model_zf_l S Z b.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  obtain ⟨c,hc⟩ := (od_code_range_l I W).mp (hod_od_l z.property)
  obtain ⟨β,hβ⟩ := theta_exists W (b.real Z)
  have j := la_inner_l Z b.transitive
  have cord := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val
    j.inj j.full).mp (od_eval_ordinal_l _ W hc)
  have bord := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val
    j.inj j.full).mp hβ.1
  obtain ⟨q, hq⟩ := inner.ord _ cord
  obtain ⟨θ, hθ⟩ := inner.ord _ bord
  let ρ : Env N 2 := ⟨fun i => [q,θ].get i, fun _ => p⟩
  have ord (i) : M.IsOrdinal (e (ρ.bound i)) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) i
    · exact hq.symm ▸ cord
    · exact hθ.symm ▸ bord
  apply ob_source_l ZN formula ρ (fun i =>
    (KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP Z) e inner.inj inner.full).mpr (ord i))
  intro y
  rw [read ZN]
  constructor
  · rintro ⟨r,g,A,T,⟨hpp,hy,ha,hT⟩,raw⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N hp hpp
    have seed : Seed (M := N) A R T := hT
    have cmp := sep hB ((inner.full Γ (e A)).mpr ⟨A,ha,rfl⟩) b (seed.image Z ZN inner)
      ⟨β,hθ.symm,hβ⟩ (read_theta Z ZN inner seed ord hy raw)
    obtain ⟨y',_,hy'⟩ := (j.full (b.real Z) (e y)).mp ((inner.full _ _).mpr ⟨y,hy,rfl⟩)
    have ev := ((read_local Z ZN inner b cmp (β := β) (c := c) hθ.symm hq.symm hy').mp raw).2
    have eq := od_eval_unique_l I W ev hc
    exact inner.inj (hy'.symm.trans ((congrArg Subtype.val eq).trans hz))
  · rintro rfl
    obtain ⟨A,ha,hA⟩ := (inner.full Γ B).mp hB
    obtain ⟨T,t⟩ := seed_exists ZN A R
    have seed := t.image Z ZN inner
    rw [hA] at seed
    have eq := b.unique Z seed
    have cmp (y) : La_d S y ↔ La_d (e T) y := by rw [eq]
    exact ⟨R,Γ,A,T,⟨hp,hx,ha,t⟩,
      (read_local Z ZN inner b cmp (β := β) (c := c) (z := z.val)
        hθ.symm hq.symm hz).mpr ⟨hβ,hc⟩⟩

end RelativeCode

/-- Without a comparison assumption this implication still says:
if trace holds and all reals are captured, then two UB parameters with
equal Θ yield distinct Jensen domains. -/
theorem trace_missing_capture (CM : M.Models ZFC) {w R Γ : M.Domain}
    (reals : Baire_d (pairs CM) w R) (good : TopGamma (M := M) w R Γ)
    (trace : Trace (M := M) R Γ) (sep : ThetaSeparates (ZFC.models_zf_l CM) R Γ) :
    ∃ x, M.mem x R ∧ ¬ RealCapture (ZFC.models_zf_l CM) R Γ x := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨S, h⟩ := seed_exists Z R Γ
  let W := la_model_zf_l S Z h.transitive
  let r : (relativeModel Z S).Domain := ⟨R, h.contains_left Z⟩
  let g : (relativeModel Z S).Domain := ⟨Γ, h.contains_right Z⟩
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total r g
  obtain ⟨x, hx, miss⟩ := trace_omits_parameter CM reals good trace h (r := r) rfl p
  exact ⟨x.val, hx, fun cap =>
    miss (RelativeCode.ob_of_capture Z W (la_inner_l Z h.transitive)
      (R := r) (Γ := g) hp hx sep cap)⟩

open LargeCardinal

/-- Two external results used for the descriptive set-theoretic
alternative to the choice argument. Compare Woodin, *Generalizing
Gödel's Constructible Universe: The Ultimate-L Conjecture*,
Singapore 2018, slides 18–19. They are hypotheses, not axioms. -/
def WoodinPointwise : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Ultimate (ZFC.models_zf_l C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → ∀ x, A.mem x R → RealCapture (ZFC.models_zf_l C) R Γ x

def WoodinTheta : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Wd_proper_d (pairs C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → ThetaSeparates (ZFC.models_zf_l C) R Γ

theorem WoodinPointwise.separation (cap : WoodinPointwise) (cmp : WoodinTheta) :
    CountableSeparation := by
  intro A C cnt u w R Γ reals good trace
  obtain ⟨x,hx,miss⟩ := trace_missing_capture C reals good trace
    (cmp A C cnt u.woodins reals good)
  exact miss (cap A C cnt u reals good x hx)

theorem cor38_of_capture (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (cmp : WoodinTheta) :
    Derives ultimateZFC (negative supercompactSentence) :=
  native_cor38 hyp (cap.separation cmp)

theorem cor39_of_capture (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (cmp : WoodinTheta)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  native_no_definable_candidate hyp (cap.separation cmp) con

end UltimateL.Intro
