import UltimateL_WoodinSTWidthBound

/-! The union of the actual set of least Suslin widths is an internal
cardinal δ below Θ. It is the least common alphabet for *all* Suslin
sets. This does not conflate a supremum with an attained maximum. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ κ A S δ : M.Domain}

/-- The set W is not a catalogue of externally selected witnesses.
Its members are exactly M's ordinals realized as least alphabets. -/
structure GhSTWidthSup (w R θ δ : M.Domain) : Prop where
  card : M.IsCardinal J δ
  small : M.mem δ θ
  members : ∃ W, (∀ κ, M.mem κ W ↔ GhSTWidth Z w R κ) ∧
    ∀ a, M.mem a δ ↔ ∃ κ, M.mem κ W ∧ M.mem a κ
  sup : ∀ a, M.mem a δ ↔ ∃ κ, GhSTWidth Z w R κ ∧ M.mem a κ
  upper : ∀ E, GhSTSuslin Z w R E → GhOrdinaryProjection Z w δ E
  sharp : ∀ a, M.mem a δ → ∃ E, GhSTSuslin Z w R E ∧ ¬ GhOrdinaryProjection Z w a E

theorem gh_st_width_cardinal (hw : M.IsOmega w) (width : GhSTWidth Z w R κ) :
    M.IsCardinal J κ := by
  obtain ⟨ok,_,_,t,min⟩ := width
  refine ⟨ok,?_⟩
  intro i ik eq
  obtain ⟨f,bij⟩ := eq.symm Z J
  exact min i ik (gh_projection_alphabet_injection Z hw ⟨f,bij.1⟩ t)

theorem gh_st_width_supremum (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (whole : ∀ y, La_d S y)
    (th : Theta J R θ) : ∃ δ, GhSTWidthSup Z w R θ δ := by
  obtain ⟨η,et,bd⟩ := gh_st_width_bound Z real ad dc ar seed whole th
  obtainₛ W,read := ⟪κ ∈ η | GhSTWidth(w,R,κ)⟫ using J
  have law κ : M.mem κ W ↔ GhSTWidth Z w R κ :=
    (read κ).trans ⟨And.right,fun h => ⟨bd κ h,h⟩⟩
  obtainₛ δ,union := ⟪⋃W⟫
  have od := Structure.IsOrdinal.of_union K union (fun i h => ((law i).mp h).1)
  have sup a : M.mem a δ ↔ ∃ κ, GhSTWidth Z w R κ ∧ M.mem a κ :=
    (union a).trans (exists_congr fun κ => and_congr (law κ) Iff.rfl)
  have kd κ (wκ : GhSTWidth Z w R κ) : M.MemberSubset κ δ :=
    fun a ak => (sup a).mpr ⟨κ,wκ,ak⟩
  have dt : M.mem δ θ := by
    rcases KP.ordinal_trichotomy_l K od (th.1.mem et) with eq|lt|gt
    · exact eq.symm ▸ et
    · exact th.1.transitive η et δ lt
    obtain ⟨κ,wκ,ek⟩ := (sup η).mp gt
    exact (KP.mem_irrefl_d K η ((th.1.mem et).transitive κ (bd κ wκ) η ek)).elim
  have upper E (es : GhSTSuslin Z w R E) : GhOrdinaryProjection Z w δ E := by
    obtain ⟨er,q,oq,t⟩ := es
    obtain ⟨κ,_,ok,tree,min⟩ := gh_st_least_width Z real th oq t
    exact gh_projection_alphabet_injection Z real.1
      (ZF.exists_inclusionInjection Z J (kd κ ⟨ok.1,E,er,tree,min⟩)) tree
  have sharp a (ad' : M.mem a δ) :
      ∃ E, GhSTSuslin Z w R E ∧ ¬ GhOrdinaryProjection Z w a E := by
    obtain ⟨κ,⟨ok,E,er,t,min⟩,ak⟩ := (sup a).mp ad'
    exact ⟨E,⟨er,κ,ok,t⟩,min a ak⟩
  refine ⟨δ,⟨od,?_⟩,dt,⟨W,law,union⟩,sup,upper,sharp⟩
  intro a ha eq
  obtain ⟨f,bij⟩ := eq.symm Z J
  obtain ⟨E,es,no⟩ := sharp a ha
  exact no (gh_projection_alphabet_injection Z real.1 ⟨f,bij.1⟩ (upper E es))

theorem gh_st_trace_supremum : GhTraced fun {_N} W R => ∀ w θ,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R →
    Theta (kp_pair_l (ZF.modelsKP W)) R θ → ∃ δ, GhSTWidthSup W w R θ δ := by
  intro V C cnt pc tr v R A S outer sub ub t D w θ real th
  let W := la_model_zf_l S D t.transitive
  let B : (relativeModel D S).Domain := ⟨A,t.contains_left D⟩
  obtain ⟨ad,_,z,_,nr,_,dc,_⟩ := gh_traced_local_ad_plus_checked V C cnt pc tr outer sub ub t
  obtain rfl : z=w := nr.1.eq_l W.1 real.1
  obtain ⟨s,hs⟩ := seed_exists W B (t.real D)
  have eqs : s.val=S := (hs.image D W (la_inner_l D t.transitive)).unique D t
  have all : ∀ y : (relativeModel D S).Domain, La_d s y := by
    have eq : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : (relativeModel D S).Domain) := Subtype.ext eqs
    rw [eq]
    exact la_model_all_l D t.transitive
  have ar : (relativeModel D S).MemberSubset B (t.real D) := fun y h => sub y.val h
  exact gh_st_width_supremum W real ad dc ar hs all th

#print axioms gh_st_width_cardinal
#print axioms gh_st_width_supremum
#print axioms gh_st_trace_supremum
end UltimateL.Intro.RankMarker
