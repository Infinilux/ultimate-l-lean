import UltimateL_WoodinLocalUB

/-! A partial real code for a Jensen level bounds its index, including
index zero. No choice of a representative for each decoded set is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The domain may be a proper subset of R, and different reals may
denote the same element. Only the restriction to R × Y is read. -/
def PartialRealCode (R Y F : M.Domain) : Prop :=
  (∀ x, M.mem x R → ∀ y, M.mem y Y → ∀ z, M.mem z Y →
    Rd_entry_d (M := M) x y F → Rd_entry_d (M := M) x z F → y = z) ∧
  ∀ y, M.mem y Y → ∃ x, M.mem x R ∧ Rd_entry_d (M := M) x y F

theorem partialRealCode_of_surjection {D R Y F : M.Domain}
    (sub : M.MemberSubset D R) (fn : M.IsSetFunctionFromTo I F D Y)
    (onto : M.IsSetSurjectiveOnto I F D Y) : PartialRealCode (M := M) R Y F := by
  refine ⟨fun x _ y _ z _ => fn.1.2 x y z, ?_⟩
  intro y hy
  obtain ⟨x, hx, e⟩ := onto y hy
  exact ⟨x, sub x hx, e⟩

/-- If θ were contained in Y, decoding only the θ-valued codes and
sending all other inputs to a fixed member of θ would contradict Θ. -/
theorem partial_code_excludes_theta {R Y F θ : M.Domain}
    (ht : Theta I R θ) (code : PartialRealCode (M := M) R Y F) :
    ¬ M.MemberSubset θ Y := by
  intro sub
  obtain ⟨e, he⟩ := ht.2.1.1
  obtainₛ (point) g, fg, law := ⟪x ∈ R ↦ a ∈ θ |
    (a ∈ θ ∧ rd_entry0_sat_l(x,a,F)) ∨
    (a = e ∧ ¬ (∃ b ∈ θ, rd_entry0_sat_l(x,b,F)))⟫ using I
  case value =>
    intro x hx
    by_cases h : ∃ b, M.mem b θ ∧ Rd_entry_d (M := M) x b F
    · obtain ⟨b, hb, xb⟩ := h
      refine ⟨b, hb, .inl ⟨hb, xb⟩, ?_⟩
      rintro a (⟨ha, xa⟩ | ⟨_, no⟩)
      · exact code.1 x hx b (sub b hb) a (sub a ha) xb xa
      · exact (no ⟨b, hb, xb⟩).elim
    · exact ⟨e, he, .inr ⟨rfl, h⟩, fun _ t =>
        t.elim (fun hb => (h ⟨_, hb⟩).elim) (fun eq => eq.1.symm)⟩
  apply ht.2.1.2
  refine ⟨g, fg, ?_⟩
  intro a ha
  obtain ⟨x, hx, xa⟩ := code.2 a (sub a ha)
  exact ⟨x, hx, (law x a).mpr ⟨hx, .inl ⟨ha, xa⟩⟩⟩

theorem partial_level_below_theta {R T β Y F θ : M.Domain}
    (ht : Theta I R θ) (trans : M.TransitiveSet T)
    (level : Ja_d (M := M) T β Y) (code : PartialRealCode (M := M) R Y F) :
    M.mem β θ := by
  have sub := ja_ordinal_subset_l (ZF.models_kpi_l Z) trans level.1 level.2
  have no := partial_code_excludes_theta Z ht code
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) level.1 ht.1 with eq | lt | gt
  · exact (no (eq ▸ sub)).elim
  · exact lt
  · exact (no (fun i hi => sub i (level.1.transitive.memberSubset gt i hi))).elim

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- Level descent without a separate coding map onto the ordinal,
a nonzero-index premise or an assumed inclusion of the index in Y. -/
theorem capture_from_partial_level {w r g x : K.Domain} {B T β Y F : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g) (hx : K.mem x r)
    (sub : M.MemberSubset B r.val) (ub : LocalUBAt Z d w.val r.val B)
    (s : Seed (M := M) B r.val T) (level : Ja_d (M := M) T β Y)
    (code : PartialRealCode (M := M) r.val Y F)
    (law : DefinedOn (M := M) Y x.val) (od : LevelODAt Z d k B r.val T Y) :
    RealCapture k r g x := by
  obtain ⟨θ, ht⟩ := theta_exists Z r.val
  have lt := partial_level_below_theta Z ht s.transitive level code
  have low := (v_ordinal_l I d.rank).transitive θ (theta_below_cut Z d k ht) β lt
  obtain ⟨b, t, rfl, rfl, seed⟩ := seed_at_cut Z d k sub s
  have bg := (good b).mpr ⟨fun y h => sub y.val h, cut_ub_local Z d k ub⟩
  obtain ⟨a, y, _, ey, h, defn⟩ := level_down Z d k low level law
  exact level_capture k real hx bg seed h defn (od b r t rfl rfl rfl seed _ ey)

#print axioms partial_code_excludes_theta
#print axioms partial_level_below_theta
#print axioms capture_from_partial_level
end UltimateL.Intro.RankMarker
