import UltimateL_Intro_PreorderTransfer

/-!
# A reduction of the Θ comparison to Wadge comparison

For each parameter B and relation Q on pairs of reals in L(A,ℝ) it
suffices to use one of two closed response graphs. We do not assume
that the models agree on the sets of reals. The comparison principle
itself (or the determinacy theorem yielding it) is still an input.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF) {w R A B S T F Γ θ ψ : M.Domain}
    (s : Seed (M := M) A R S) (t : Seed (M := M) B R T)

include s in
theorem inhabited (sub : M.MemberSubset B R) (miss : ¬ La_d S B) :
    ∃ x, (relativeModel Z T).mem x (t.real Z) ∧ (relativeModel Z T).mem x (param Z t) := by
  have nz : ∃ x, M.mem x B := by
    apply Classical.byContradiction
    intro no
    let L := la_model_zf_l S Z s.transitive
    obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP L)
    have k := la_inner_l Z s.transitive
    have eq : e.val = B := by
      apply Z.1.eq_of_same_members
      intro x
      exact iff_of_false (fun h => (k.full e x).mp h |>.elim fun y hy => empty y hy.1)
        (fun h => no ⟨x,h⟩)
    exact miss (eq ▸ e.property)
  obtain ⟨x,hx⟩ := nz
  have k := la_inner_l Z t.transitive
  obtain ⟨y,hy,rfl⟩ := (k.full (param Z t) x).mp hx
  exact ⟨y,sub _ hx,hy⟩

theorem onto_below {X : Structure.{v}} (ZX : X.Models ZF)
    {R θ α : X.Domain} (ht : Theta (kp_pair_l (ZF.modelsKP ZX)) R θ)
    (h : X.mem α θ) (ne : ∃ i, X.mem i α) :
    ∃ f, X.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZX)) f R α ∧
      X.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP ZX)) f R α :=
  Classical.byContradiction (fun no => ht.2.2 α h ⟨ne,no⟩)

theorem param_mem_of_theta_le
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w F)
    (sa : M.MemberSubset A R) (sb : M.MemberSubset B R)
    (alt : ∀ Q, La_d S Q → Alternative (M := M) R F B Q)
    (ha : ThetaAt Z s θ) (hb : ThetaAt Z t ψ)
    (le : M.MemberSubset ψ θ) : La_d S B := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨b,valid,cover⟩ := cover_of_alternative Z s t reals finite sb alt miss
  obtain ⟨i,comm⟩ := common_map Z s t (cover.param_mem Z s t sa)
  obtain ⟨a,rfl,hta⟩ := ha
  obtain ⟨d,rfl,htd⟩ := hb
  refine diagonal (la_model_zf_l T Z t.transitive) valid (inhabited Z s t sb miss) htd ?_
  intro α hα nz
  have low : (relativeModel Z T).mem α (i.map a) := by
    change M.mem α.val (i.map a).val
    rw [comm]
    exact le _ hα
  obtain ⟨β,hβ,rfl⟩ := (i.full a α).mp low
  obtain ⟨z,hz⟩ := nz
  obtain ⟨y,hy,_⟩ := (i.full β z).mp hz
  obtain ⟨f,fn,onto⟩ := onto_below (la_model_zf_l S Z s.transitive) hta hβ ⟨y,hy⟩
  exact cover.presents Z s t i comm (hta.1.mem hβ) fn onto

/-- Monotonicity needs no determinacy or comparison. -/
theorem theta_mono (ha : ThetaAt Z s θ) (hb : ThetaAt Z t ψ)
    (mem : La_d S B) : M.MemberSubset ψ θ := by
  obtain ⟨i,comm⟩ := common_map Z t s mem
  obtain ⟨a,rfl,hta⟩ := ha
  obtain ⟨d,rfl,htd⟩ := hb
  let L := la_model_zf_l S Z s.transitive
  let W := la_model_zf_l T Z t.transitive
  have j := la_inner_l Z s.transitive
  have k := la_inner_l Z t.transitive
  have oa := (KP.kp_ord_image_l (ZF.modelsKP L) (ZF.modelsKP Z) Subtype.val
    j.inj j.full).mp hta.1
  have od := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val
    k.inj k.full).mp htd.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) od oa with eq | lt | gt
  · exact fun _ hx => eq ▸ hx
  · exact oa.transitive _ lt
  have low : (relativeModel Z S).mem a (i.map d) := by
    change M.mem a.val (i.map d).val
    rw [comm]
    exact gt
  obtain ⟨β,hβ,rfl⟩ := (i.full d a).mp low
  obtain ⟨z,hz⟩ := hta.2.1.1
  obtain ⟨y,hy,_⟩ := (i.full β z).mp hz
  obtain ⟨f,fn,onto⟩ := onto_below W htd hβ ⟨y,hy⟩
  apply False.elim
  apply hta.2.1.2
  have eqr : i.map (t.real Z) = s.real Z := Subtype.ext (comm _)
  rw [← eqr]
  exact ⟨i.map f,KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP L) i.map i.inj i.full fn,
    move_onto W L i.inj i.full onto⟩

theorem theta_iff_inclusion
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w F)
    (sa : M.MemberSubset A R) (sb : M.MemberSubset B R)
    (alt : ∀ Q, La_d S Q → Alternative (M := M) R F B Q)
    (ha : ThetaAt Z s θ) (hb : ThetaAt Z t ψ) :
    M.MemberSubset ψ θ ↔ ∀ x, La_d T x → La_d S x :=
  ⟨fun le => subsets Z t s (param_mem_of_theta_le Z s t reals finite sa sb alt ha hb le),
    fun dom => theta_mono Z s t ha hb (dom _ (t.contains_left Z))⟩


def Alternatives (R Γ F : M.Domain) : Prop :=
  ∀ {A B S}, M.mem A Γ → M.mem B Γ → Seed (M := M) A R S →
    ∀ Q, La_d S Q → Alternative (M := M) R F B Q

theorem theta_separates (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : TopGamma (M := M) w R Γ)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w F)
    (alts : Alternatives (M := M) R Γ F) : ThetaSeparates Z R Γ := by
  intro A B S T θ ha hb s t ht hu y
  have sa := ((good _).mp ha).1
  have sb := ((good _).mp hb).1
  have le : M.MemberSubset θ θ := fun _ => id
  exact ⟨(theta_iff_inclusion Z t s reals finite sb sa (alts hb ha t) hu ht).mp le y,
    (theta_iff_inclusion Z s t reals finite sa sb (alts ha hb s) ht hu).mp le y⟩

end UltimateL.Intro.Wadge

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive LargeCardinal
open UltimateL.Sealing

/-- A closed-graph version of Wadge comparison. Q is used only on
pairs of reals. The hypothesis is needed for relations in relative
Jensen models of UB sets, not for arbitrary subsets of ℝ² in V. -/
def WoodinWadge : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Wd_proper_d (pairs C) → ∀ {w R Γ F : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → Fseq_space_d (pairs C) w w F →
        Wadge.Alternatives (M := A) R Γ F

theorem WoodinWadge.theta (cmp : WoodinWadge) : WoodinTheta := by
  intro A C cnt pc w R Γ reals good
  let Z := ZFC.models_zf_l C
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l (pairs C) Z reals.1 w
  intro _ _ _ _ _ hA hB a b ha hb
  exact Wadge.theta_separates Z reals good finite (cmp A C cnt pc reals good finite) hA hB a b ha hb

theorem cor38_of_wadge (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (cmp : WoodinWadge) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_capture hyp cap cmp.theta

theorem cor39_of_wadge (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (cmp : WoodinWadge)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_capture hyp cap cmp.theta con

end UltimateL.Intro
