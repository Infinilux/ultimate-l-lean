import UltimateL_WoodinGHDecoderTask
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Only the answers to the current query have to be topologically closed.
No requirement is imposed on either the word or the full slice. -/
def GhClosedAnswers (I R Y : M.Domain) {k : Nat} (p : Rt_form_m (k+1))
    (v : Fin k → M.Domain) : Prop :=
  ∀ x, M.mem x R →
    (∀ s, M.mem s I → M.MemberSubset s x →
      ∃ y, M.mem y R ∧ M.MemberSubset s y ∧ Rt_truth_d Y R p (Fin.cases y v)) →
    Rt_truth_d Y R p (Fin.cases x v)

/-- In fact closed fibres stabilize exactly as sets on a large family.
One only stabilizes their countable cylinder-hit profile; no section or
selector of reals from the fibres is constructed. -/
theorem gh_closed_answer_stability {w R I G h X U A : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (au : M.mem A U) {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (closed : ∀ d Y, M.mem d A → GhWordSlice (M := M) R G h d Y →
      GhClosedAnswers (M := M) I R Y p v) :
    ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ d e Y T, M.mem d B → M.mem e B →
        GhWordSlice (M := M) R G h d Y → GhWordSlice (M := M) R G h e T →
        ∀ x, M.mem x R →
          (Rt_truth_d Y R p (Fin.cases x v) ↔ Rt_truth_d T R p (Fin.cases x v)) := by
  obtain ⟨H,tests⟩ := gh_cylinder_tests Z hw idx R
  obtain ⟨W,read⟩ := gh_slice_relation Z A R G h p v
  obtain ⟨B,bu,ba,profile⟩ := gh_answer_profile Z u cc R W H au
  refine ⟨B,bu,ba,?_⟩
  have transfer d e Y T (db : M.mem d B) (eb : M.mem e B)
      (sd : GhWordSlice (M := M) R G h d Y) (se : GhWordSlice (M := M) R G h e T)
      x (xr : M.mem x R) (yes : Rt_truth_d Y R p (Fin.cases x v)) :
      Rt_truth_d T R p (Fin.cases x v) := by
    apply closed e T (ba e eb) se x xr
    intro s si sx
    obtain ⟨i,iw,law⟩ := tests s si
    have word : Rd_entry_d d x W := (read d x).mpr ⟨ba d db,xr,fun Y' sl' =>
      gh_word_slice_unique Z sd sl' ▸ yes⟩
    obtain ⟨y,yr,iy,ey⟩ := profile d e db eb i iw ⟨x,xr,(law x xr).mpr sx,word⟩
    exact ⟨y,yr,(law y yr).mp iy,((read e y).mp ey).2.2 T se⟩
  intro d e Y T db eb sd se x xr
  exact ⟨transfer d e Y T db eb sd se x xr,transfer e d T Y eb db se sd x xr⟩

theorem gh_fixed_answer_of_closed_fibres {w R I G h X U : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (closed : GhSliceLarge (M := M) U R G h
      (fun Y => GhClosedAnswers (M := M) I R Y p v)) :
    GhFixedAnswer (M := M) U R G h p v := by
  intro nonempty
  obtain ⟨A,au,info⟩ := (gh_slice_and u).mpr ⟨closed,nonempty⟩
  obtain ⟨B,bu,ba,stable⟩ := gh_closed_answer_stability Z hw idx u cc au p v
    (fun d Y da sy => (info d Y da sy).1)
  obtain ⟨d,db⟩ := u.2.1 B bu
  obtain ⟨Y,sy⟩ := gh_word_slice Z R G h d
  obtain ⟨x,xr,xp⟩ := (info d Y (ba d db) sy).2
  exact ⟨x,xr,B,bu,fun e T eb st => (stable d e Y T db eb sy st x xr).mp xp⟩


/-- A topology argument for a family given by an actual set-coded
relation; the predicate may involve arbitrary set parameters. -/
theorem gh_closed_rows_stable {w R I X U A W : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U) (au : M.mem A U)
    (closed : ∀ d, M.mem d A → ∀ x, M.mem x R →
       (∀ s, M.mem s I → M.MemberSubset s x → ∃ y, M.mem y R ∧
         M.MemberSubset s y ∧ Rd_entry_d d y W) → Rd_entry_d d x W) :
    ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ d e, M.mem d B → M.mem e B → ∀ x, M.mem x R → (Rd_entry_d d x W ↔ Rd_entry_d e x W) := by
  obtain ⟨H,tests⟩ := gh_cylinder_tests Z hw idx R
  obtain ⟨B,bu,ba,profile⟩ := gh_answer_profile Z u cc R W H au
  refine ⟨B,bu,ba,?_⟩
  have step d e (db : M.mem d B) (eb : M.mem e B) x (xr : M.mem x R)
      (hit : Rd_entry_d d x W) : Rd_entry_d e x W := by
    apply closed e (ba e eb) x xr
    intro s si sx
    obtain ⟨i,iw,law⟩ := tests s si
    obtain ⟨y,yr,iy,ey⟩ :=
      profile d e db eb i iw ⟨x,xr,(law x xr).mpr sx,hit⟩
    exact ⟨y,yr,(law y yr).mp iy,ey⟩
  intro d e db eb x xr
  exact ⟨step d e db eb x xr,step e d eb db x xr⟩

/-- Codes of candidate extra predecessors of the protected name set C.
C is an arbitrary parameter and need not itself be real-coded. -/
set_predicate GhLeakCode / ghLeakCode_m (w R f g C c) in M :=
 ⟪∃ a ∈ R, ∃ b ∈ C, a ∉ C ∧ GhCodePair(w,f,g,a,b,c)⟫

/-- The real-level bad-edge test is exactly predecessor closure of
the graph read from the slice. There is no extraneous coding premise. -/
theorem gh_no_leak_iff_predclosed {w R f g C Y P : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset C R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) :
    (∀ c, M.mem c R → GhLeakCode (M := M) w R f g C c → ¬ M.mem c Y) ↔
    (∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P → M.mem a C) := by
  constructor
  · intro safe a b ar bc ab
    obtain ⟨_,_,c,pair,cy⟩ := (read a b).mp ab
    apply Classical.byContradiction
    intro ac
    exact safe c ((real.2 c).mpr (fn0_function_l (ZF.modelsKP Z) pair.1))
      ⟨a,ar,b,bc,ac,pair⟩ cy
  · intro closed c _ test cy
    obtain ⟨a,ar,b,bc,ac,pair⟩ := test
    exact ac (closed a b ar bc ((read a b).mpr ⟨ar,sub b bc,c,pair,cy⟩))

/-- The concrete closure needed to protect the root of a weak collapse:
provided the bad-edge code fibre of each relevant word is closed,
positive and negative atom preservation is enough to transfer "no extra
predecessor." In particular one does not select the leaking edge. -/
theorem gh_predclosed_vote_of_closed_leaks {w R I f g P G E X U h C : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (vote : GhActualVote (M := M) w R P G E X U h)
    (safe : ∀ c, M.mem c R → GhLeakCode (M := M) w R f g C c → ¬ M.mem c E)
    (closed : GhSliceLarge (M := M) U R G h (fun Y =>
      ∀ c, M.mem c R →
        (∀ s, M.mem s I → M.MemberSubset s c → ∃ y, M.mem y R ∧
          M.MemberSubset s y ∧ GhLeakCode (M := M) w R f g C y ∧ M.mem y Y) →
        GhLeakCode (M := M) w R f g C c ∧ M.mem c Y)) :
    GhSliceLarge (M := M) U R G h (fun Y =>
      ∀ c, M.mem c R → GhLeakCode (M := M) w R f g C c → ¬ M.mem c Y) := by
  obtain ⟨_,u,cc,_,map,red⟩ := vote
  obtain ⟨A,au,pure⟩ := closed
  obtainₛ V,pow := ⟪𝒫(R)⟫
  obtainₛ T,un := ⟪A ∪ R⟫
  obtainₛ W,_rel,read := ⟪d,c ∈ T | d ∈ A ∧ c ∈ R ∧ GhLeakCode(w,R,f,g,C,c) ∧
    ∃ Y ∈ V, GhWordSlice(R,G,h,d,Y) ∧ c ∈ Y⟫ using J
  have law d Y c (da : M.mem d A) (cr : M.mem c R)
      (sl : GhWordSlice (M := M) R G h d Y) :
      Rd_entry_d d c W ↔ GhLeakCode (M := M) w R f g C c ∧ M.mem c Y := by
    constructor
    · rintro dc
      obtain ⟨_,_,_,_,leak,Y',_,sl',cy⟩ := (read d c).mp dc
      exact ⟨leak,gh_word_slice_unique Z sl' sl ▸ cy⟩
    · rintro ⟨leak,cy⟩
      exact (read d c).mpr ⟨(un d).mpr (.inl da),(un c).mpr (.inr cr),da,cr,leak,Y,
        (pow Y).mpr (fun t ty => ((sl t).mp ty).1),sl,cy⟩
  obtain ⟨B,bu,ba,steady⟩ := gh_closed_rows_stable Z hw idx u cc au (W := W) (by
    intro d da c cr approx
    obtain ⟨Y,sl⟩ := gh_word_slice Z R G h d
    apply (law d Y c da cr sl).mpr
    apply pure d Y da sl c cr
    intro s si sc
    obtain ⟨y,yr,sy,dy⟩ := approx s si sc
    exact ⟨y,yr,sy,(law d Y y da yr sl).mp dy⟩)
  refine ⟨B,bu,?_⟩
  intro d Y db sl c cr leak cy
  have hit := (law d Y c (ba d db) cr sl).mpr ⟨leak,cy⟩
  apply safe c cr leak
  apply (gh_slice_atom Z map red cr).mpr
  refine ⟨B,bu,?_⟩
  intro e S eb se
  exact ((law e S c (ba e eb) cr se).mp ((steady d e db eb c cr).mp hit)).2

#print axioms gh_closed_answer_stability
#print axioms gh_fixed_answer_of_closed_fibres
#print axioms gh_closed_rows_stable
#print axioms gh_no_leak_iff_predclosed
#print axioms gh_predclosed_vote_of_closed_leaks
end UltimateL.Intro.RankMarker
