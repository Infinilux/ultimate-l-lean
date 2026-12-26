import UltimateL_WoodinGHUnionProgram

/-! Evaluate signed jumps by decreasing the current norm and carrying one truth bit. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

def GhUnionJumpRun (w R κ F P d D : M.Domain) : Prop :=
  ∀ v b a p h c s, M.mem v R → GhTagPair Z w R b v a p → GhTagPair Z w R h p c s →
    (Rd_entry_d v d D ↔
      (¬ GhRankLt (M:=M) κ F h a ∧ b ≠ d) ∨ (GhRankLt (M:=M) κ F h a ∧
        ∃ y, M.mem y R ∧ GhRun (M:=M) P c p y ∧ ∃ o, M.mem o R ∧ (o = d ↔ ¬ (b=d ↔ s=d)) ∧
          ∃ t, M.mem t R ∧ GhTagPair Z w R o t h y ∧ Rd_entry_d t d D))

include real ad dc th in
set_option maxHeartbeats 5300000 in
theorem gh_union_jump_run (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F))
    (ev : GhResponseTest Z w R θ P) (dr : M.mem d R) :
    ∃ D, GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y D) ∧ GhUnionJumpRun Z w R κ F P d D := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  let mid x := l (r x)
  let end' x := r (r x)
  have mn : GhRealName (M:=M) w mid := gh_real_comp Z real co.1 co.2.1
  have en : GhRealName (M:=M) w end' := gh_real_comp Z real co.2.1 co.2.1
  let base v (_ : M.Domain) := ¬ GhRankLt (M:=M) κ F (l (end' v)) (mid v) ∧ l v ≠ d
  let edge v t := GhRankLt (M:=M) κ F (l (end' v)) (mid v) ∧ mid t = l (end' v) ∧
    GhRun (M:=M) P (mid (end' v)) (end' v) (end' t) ∧ (l t = d ↔ ¬ (l v = d ↔ end' (end' v) = d))
  have bp : GhBinaryTest Z w R θ base := by
    intro v y nv _
    have h := gh_real_comp Z real co.1 (gh_real_comp Z real en nv)
    have lt := cmp h (gh_real_comp Z real mn nv)
    have yes := gh_pc_const Z real ad dc th top (gh_real_comp Z real co.1 nv) d
    exact gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th lt) (gh_pc_not Z real ad dc th yes)
  have ep : GhBinaryTest Z w R θ edge := by
    intro v t nv nt
    have p := gh_real_comp Z real en nv
    have h := gh_real_comp Z real co.1 p
    have lt := cmp h (gh_real_comp Z real mn nv)
    have eq := gh_pc_eq Z real ad dc th top (gh_real_comp Z real mn nt) h
    have run := ev (gh_real_comp Z real mn p) p (gh_real_comp Z real en nt)
    have bit := gh_pc_iff Z real ad dc th (gh_pc_const Z real ad dc th top (gh_real_comp Z real co.1 nv) d)
      (gh_pc_const Z real ad dc th top (gh_real_comp Z real en p) d)
    have flip := gh_pc_iff Z real ad dc th (gh_pc_const Z real ad dc th top (gh_real_comp Z real co.1 nt) d)
      (gh_pc_not Z real ad dc th bit)
    exact gh_pc_and Z real ad dc th lt (gh_pc_and Z real ad dc th eq (gh_pc_and Z real ad dc th run flip))
  obtain ⟨D,pc,law⟩ := gh_union_program Z real ad dc th @bp @ep
  have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
  have split v (vf : Fn0_d w w v) : GhTagPair Z w R (l v) v (mid v) (end' v) :=
    ⟨_,rr (co.2.1.2.2 _ vf),spl _ vf,spl _ (co.2.1.2.2 _ vf)⟩
  refine ⟨D,@pc,?_⟩
  intro v b a p h c s vr state word
  have vf := fn0_of_function_l K ((real.2 _).mp vr)
  obtain ⟨rfl,rfl,rfl⟩ := gh_tag_pair_eq Z real.1 (split _ vf) state
  obtain ⟨rfl,rfl,rfl⟩ := gh_tag_pair_eq Z real.1 (split _ (en.2.2 _ vf)) word
  refine (law _ _ vr dr).trans (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨t,tr,⟨lt,e,run,flip⟩,done⟩
    have tf := fn0_of_function_l K ((real.2 _).mp tr)
    exact ⟨lt,_,rr (en.2.2 _ tf),run,_,rr (co.1.2.2 _ tf),flip,t,tr,e ▸ split _ tf,done⟩
  rintro ⟨lt,y,_,run,o,_,flip,t,tr,st,done⟩
  have tf := fn0_of_function_l K ((real.2 _).mp tr)
  obtain ⟨rfl,e,rfl⟩ := gh_tag_pair_eq Z real.1 (split _ tf) st
  exact ⟨t,tr,⟨lt,e,run,flip⟩,done⟩

#print axioms gh_union_jump_run
end UltimateL.Intro.RankMarker
