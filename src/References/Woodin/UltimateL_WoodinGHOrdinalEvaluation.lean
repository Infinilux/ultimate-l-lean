import UltimateL_WoodinGHFirstUnion

/-! A single evaluated ordinal Boolean code for one omitted real set forces
the first union exit used by the local coding argument. This does not assert
that such a code is available. All graphs of children and values are internal;
the proof uses model foundation, not external well-foundedness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ δ H E t : M.Domain}

/-- Values are read from a single model-internal graph. At a union node the
children can be repeated, and each entry is linked to a strictly earlier node. -/
def GhOrdinalEvaluation (w R θ δ H : M.Domain) : Prop :=
  M.IsSetFunction J H ∧ ∀ i, M.mem i δ → ∀ A, Rd_entry_d i A H →
    GhPresented Z w R θ A ∨
    (∃ j B, M.mem j i ∧ Rd_entry_d j B H ∧
      ∀ x, M.mem x A ↔ M.mem x R ∧ ¬ M.mem x B) ∨
    (∃ κ W, M.IsOrdinal κ ∧ GhIndexUnion (M := M) R W κ A ∧
      ∀ k, M.mem k κ → ∃ j B, M.mem j i ∧ Rd_entry_d j B H ∧
        GhIndexCell (M := M) R W k B)

theorem gh_bad_union_of_ordinal_evaluation
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ord : M.IsOrdinal δ) (ev : GhOrdinalEvaluation Z w R θ δ H)
    (ti : M.mem t δ) (te : Rd_entry_d t E H) (no : ¬ GhPresented Z w R θ E) :
    ∃ Λ, M.IsOrdinal Λ ∧ ¬ GhUnionClosed Z w R θ Λ := by
  obtainₛ X,get := ⟪i ∈ δ | ∃ A, rd_entry0_sat_l(i,A,H) ∧ ¬ GhPresented(w,R,θ,A)⟫
  obtain ⟨i,ix,min⟩ := KP.mem_minimal_exists_d K ⟨t,(get t).mpr ⟨ti,E,te,no⟩⟩
  obtain ⟨id,A,ia,miss⟩ := (get i).mp ix
  have earlier j B (ji : M.mem j i) (jb : Rd_entry_d j B H) : GhPresented Z w R θ B := by
    apply Classical.byContradiction
    intro hm
    exact min j ((get j).mpr ⟨ord.transitive i id j ji,B,jb,hm⟩) ji
  rcases ev.2 i id A ia with h|⟨j,B,ji,jb,com⟩|⟨κ,W,ko,un,children⟩
  · exact (miss h).elim
  · exact (miss (gh_plain_complement Z real ad dc th (earlier j B ji jb) com).1).elim
  · refine ⟨κ,ko,fun closed => miss (closed W ?_ A un)⟩
    intro k kk C cell
    obtain ⟨j,B,ji,jb,other⟩ := children k kk
    have eq := Z.1.eq_of_same_members B C fun x => (other x).trans (cell x).symm
    exact eq ▸ earlier j B ji jb

theorem gh_first_exit_of_ordinal_evaluation
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ord : M.IsOrdinal δ) (ev : GhOrdinalEvaluation Z w R θ δ H)
    (ti : M.mem t δ) (te : Rd_entry_d t E H) (no : ¬ GhPresented Z w R θ E) :
    ∃ κ, M.IsOrdinal κ ∧ ¬ GhUnionClosed Z w R θ κ ∧
      ∀ i, M.mem i κ → GhUnionClosed Z w R θ i := by
  obtain ⟨Λ,lo,lb⟩ := gh_bad_union_of_ordinal_evaluation Z real ad dc th ord ev ti te no
  obtain ⟨κ,ko,_,kb,first⟩ := gh_first_union Z lo lb
  exact ⟨κ,ko,kb,first⟩

#print axioms gh_bad_union_of_ordinal_evaluation
#print axioms gh_first_exit_of_ordinal_evaluation
end UltimateL.Intro.RankMarker
