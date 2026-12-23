import UltimateL_WoodinGHCutEdges

/-! The output rank is fixed throughout the entire finite run, including nested calls. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

variable (runs : ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
    ∀ E, GhCutEdges Z w R η F P a b t u i E →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y))

include rank in
set_option maxHeartbeats 1700000 in
theorem gh_cut_runs (w N D z P a b t u : M.Domain) :
    ∃ U, ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
      ∀ E, GhCutEdges Z w R η F P a b t u i E →
        (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y) := by
  obtainₛ U,_rel,get := ⟪p,y ∈ R | ∃ i, rd_entry0_sat_l(y,i,F) ∧ ∃ E,
    GhCutEdges(w,R,η,F,P,a,b,t,u,i,E) ∧ GhFiniteRun(w,R,N,D,E,z,p,y)⟫ using J
  refine ⟨U,?_⟩
  intro p y pr yr i yi E h
  refine ⟨fun py => ?_,fun run => (get p y).mpr ⟨pr,yr,i,yi,E,h,run⟩⟩
  obtain ⟨_,_,j,yj,S,s,run⟩ := (get p y).mp py
  obtain rfl := rank.1.2 _ _ _ yi yj
  obtain rfl : E = S := Z.1.eq_of_same_members _ _ fun d => (h d).trans (s d).symm
  exact run

include real rank np zero zw emits runs in
set_option maxHeartbeats 1700000 in
theorem gh_cut_programs :
    GhFilteredPrograms Z w R η F P a b t u U (GhKeepRank (M := M) F) := by
  intro p y pr yr
  obtain ⟨i,_,yi⟩ := rank.2.2 y yr
  obtain ⟨E,edges⟩ := gh_cut_edges Z w R η F P a b t u i
  obtain ⟨V,rows,read⟩ := gh_finite_rows Z real np zero zw D E
  have agree q (qr : M.mem q R) := (runs q y qr yr i yi E edges).trans (read q y qr yr).symm
  refine (agree p pr).trans ((rows p y pr yr).trans (or_congr
    ((emits p y).trans ((and_iff_right pr).trans (and_iff_right yr))) ?_))
  refine exists_congr fun q => and_congr_right fun qr => and_congr ?_ (agree q qr).symm
  exact (gh_cut_read Z edges p q).trans ((and_iff_right pr).trans
    ((and_iff_right qr).trans (gh_cut_filtered Z rank yi)))

include real rank ord onto tags response np zero zw emits runs in
theorem gh_cut_coverage (ad : AD_d J) (A : M.Domain)
    (hit : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) :
    GhCoverGoal (M := M) R η F U A := by
  have prog := gh_cut_programs Z real np zero zw rank emits runs
  have valid y j (yj : Rd_entry_d y j F) : GhKeepRank (M := M) F y j := by
    intro k yk
    obtain rfl := rank.1.2 _ _ _ yj yk
    exact KP.mem_irrefl_d K _
  exact gh_cover_of_ops Z real ord
    (gh_filtered_ops Z real tags response ord rank.1.2 onto valid prog) hit ad

#print axioms gh_cut_runs
#print axioms gh_cut_programs
#print axioms gh_cut_coverage
end UltimateL.Intro.RankMarker
