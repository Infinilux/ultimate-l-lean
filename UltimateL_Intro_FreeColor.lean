import UltimateL_Intro_TailColor
import YesMetaZFC.SetTheory.Filter.AlmostChain

/-!
# Producing the bad colour from a free ultrafilter

This construction takes place in the model with choice. The resulting
statement about A is bounded; A can therefore be used in a larger model
without transporting a claim of maximality about the ultrafilter.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive FilterZF
universe u
variable {M : Structure.{u}} {w R d A n U B C : M.Domain}

/-- Every two members meet arbitrarily far out in the internal ω. -/
theorem meet_tail (Z : M.Models ZF)
    (max : Maximal_d (ℳ := M) w U)
    (free : ∀ E, M.mem E U → ¬Finite_d (kp_pair_l (ZF.modelsKP Z)) w E)
    (hn : M.mem n w) (hb : M.mem B U) (hc : M.mem C U) :
    ∃ i, M.mem i w ∧ ¬ M.mem i n ∧ M.mem i B ∧ M.mem i C := by
  obtain ⟨S, hs, sb, sc⟩ := max.1.2.2.2 B C hb hc
  apply Classical.byContradiction
  intro no
  refine free S hs ⟨n, hn, ZF.exists_inclusionInjection Z _ ?_⟩
  intro i hi
  exact Classical.byContradiction fun ni =>
    no ⟨i, max.1.1 S hs i hi, ni, sb i hi, sc i hi⟩

/-- If two sets are complementary off a finite prefix, exactly one lies
in the given free ultrafilter. -/
theorem decides_tail (Z : M.Models ZF)
    (max : Maximal_d (ℳ := M) w U)
    (free : ∀ E, M.mem E U → ¬Finite_d (kp_pair_l (ZF.modelsKP Z)) w E)
    (hn : M.mem n w) (hb : M.MemberSubset B w) (hc : M.MemberSubset C w)
    (opp : ∀ i, M.mem i w → ¬M.mem i n → (M.mem i C ↔ ¬ M.mem i B)) :
    M.mem B U ↔ ¬M.mem C U := by
  constructor
  · intro bu cu
    obtain ⟨i, hi, ni, ib, ic⟩ := meet_tail Z max free hn bu cu
    exact (opp i hi ni).mp ic ib
  · intro nc
    obtainₛ P, power := ⟪𝒫(w)⟫
    obtainₛ B', bb := ⟪i ∈ w | i ∉ B⟫
    obtainₛ C', cc := ⟪i ∈ w | i ∉ C⟫
    rcases maximal_decides_d (ZF.modelsKP Z) power max hb bb with bu | bu
    · exact bu
    have cu := (maximal_decides_d (ZF.modelsKP Z) power max hc cc).resolve_left nc
    obtain ⟨i, hi, ni, ib, ic⟩ := meet_tail Z max free hn bu cu
    exact (((cc i).mp ic).2 ((opp i hi ni).mpr ((bb i).mp ib).2)).elim

/-- The class A of r whose d-fibre belongs to a fixed free ultrafilter.
This statement does not even require that R consist of functions. -/
theorem color_of_free (Z : M.Models ZF)
    (max : Maximal_d (ℳ := M) w U)
    (free : ∀ E, M.mem E U → ¬Finite_d (kp_pair_l (ZF.modelsKP Z)) w E)
    (R d : M.Domain) : ∃ A, M.MemberSubset A R ∧ TailColor (M := M) w R d A := by
  obtainₛ A, law := ⟪r ∈ R | ∃ B ∈ U, ∀ i, i ∈ B ↔ i ∈ w ∧ rd_entry0_sat_l(i,d,r)⟫
  have read {r B} (hr : M.mem r R) (cut : ∀ i, M.mem i B ↔ M.mem i w ∧ Rd_entry_d i d r) :
      M.mem r A ↔ M.mem B U := by
    refine (law r).trans ⟨?_, fun h => ⟨hr, B, h, cut⟩⟩
    rintro ⟨_, C, hc, same⟩
    have eq := Z.1.eq_of_same_members C B (fun i => (same i).trans (cut i).symm)
    exact eq ▸ hc
  refine ⟨A, fun r hr => ((law r).mp hr).1, ?_⟩
  intro r hr s hs n hn swap
  obtainₛ B, br := ⟪i ∈ w | rd_entry0_sat_l(i,d,r)⟫
  obtainₛ C, cs := ⟪i ∈ w | rd_entry0_sat_l(i,d,s)⟫
  rw [read hr br, read hs cs]
  refine decides_tail Z max free hn (fun i hi => ((br i).mp hi).1)
    (fun i hi => ((cs i).mp hi).1) ?_
  intro i hi ni
  rw [cs i, br i, and_iff_right hi, and_iff_right hi]
  exact swap i hi ni

/-- The existence of a free ultrafilter is the only use of choice in
the production of the colour. -/
theorem color_exists (CM : M.Models ZFC) (hw : M.IsOmega w) (R d : M.Domain) :
    ∃ A, M.MemberSubset A R ∧ TailColor (M := M) w R d A := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨E, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain ⟨U, max, free, _⟩ := fi_almost_chain_ultrafilter_l I CM hw (S := E)
    (fun a ha => (empty a ha).elim) (fun a ha => (empty a ha).elim)
  exact color_of_free Z max free R d

/-- In any model of ZFC there is a non-universally-Baire set of reals.
The inner model application below uses the stronger bounded witness. -/
theorem non_ub_exists (CM : M.Models ZFC)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R) :
    ∃ A, M.MemberSubset A R ∧ ¬ UniversalBaire (M := M) w R A := by
  obtain ⟨d, _, hd⟩ := reals.1.1.1
  obtain ⟨A, sub, color⟩ := color_exists CM reals.1 R d
  exact ⟨A, sub, color.not_ub CM reals hd⟩

end UltimateL.Intro.Category
