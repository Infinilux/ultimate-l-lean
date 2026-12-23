import UltimateL_WoodinGHUnionClean
import UltimateL_WoodinGHUnionMatch

/-! Projective tests of bisimilarity and membership for arbitrary well-founded codes on the given cardinal. -/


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


def GhUnionSim (R G H C p q d : M.Domain) : Prop :=
  ∀ a, M.mem a R → ∀ b, M.mem b R → GhUnionRel (M:=M) G H d a b →
    (∀ c, M.mem c R → GhUnionRel (M:=M) G C p c a →
      ∃ e, M.mem e R ∧ GhUnionRel (M:=M) G C q e b ∧ GhUnionRel (M:=M) G H d c e) ∧
    (∀ e, M.mem e R → GhUnionRel (M:=M) G C q e b →
      ∃ c, M.mem c R ∧ GhUnionRel (M:=M) G C p c a ∧ GhUnionRel (M:=M) G H d c e)

def GhUnionEdge (R G H C p x q y : M.Domain) : Prop :=
  ∃ a, M.mem a R ∧ GhUnionRel (M:=M) G C q a y ∧
    ∃ d, M.mem d R ∧ GhUnionSim (M:=M) R G H C p q d ∧ GhUnionRel (M:=M) G H d x a

include real ad dc th in
set_option maxHeartbeats 2800000 in
theorem gh_union_sim_pc (raw : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G H))
    (clean : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G C)) :
    GhUnionTriple Z w R θ (GhUnionSim (M:=M) R G H C) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have lift {u} (n : GhRealName (M:=M) w u) := gh_real_comp Z real n co.1
  have n := co.2.1
  intro p q d np nq nd
  unfold GhUnionSim
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th
  · have h := raw (lift (lift nd)) (lift n) n
    exact h
  apply gh_pc_and Z real ad dc th
  · apply gh_pc_all Z real ad dc th co
    apply gh_pc_imp Z real ad dc th
    · have h := clean (lift (lift (lift np))) n (lift (lift n))
      exact h
    apply gh_pc_ex Z real ad dc th co
    have h := gh_pc_and Z real ad dc th
      (clean (lift (lift (lift (lift nq)))) n (lift (lift n)))
      (raw (lift (lift (lift (lift nd)))) (lift n) n)
    exact h
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th
  · have h := clean (lift (lift (lift nq))) n (lift n)
    exact h
  apply gh_pc_ex Z real ad dc th co
  have h := gh_pc_and Z real ad dc th
    (clean (lift (lift (lift (lift np)))) n (lift (lift (lift n))))
    (raw (lift (lift (lift (lift nd)))) n (lift n))
  exact h

include real ad dc th in
set_option maxHeartbeats 1700000 in
theorem gh_union_edge_pc (raw : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G H))
    (clean : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G C)) {a b c d}
    (na : GhRealName (M:=M) w a) (nb : GhRealName (M:=M) w b)
    (nc : GhRealName (M:=M) w c) (nd : GhRealName (M:=M) w d) :
    GhPointclass Z w R θ (fun x => GhUnionEdge (M:=M) R G H C (a x) (b x) (c x) (d x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have lift {u} (n : GhRealName (M:=M) w u) := gh_real_comp Z real n co.1
  have n := co.2.1
  unfold GhUnionEdge
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_and Z real ad dc th
  · have h := clean (lift nc) n (lift nd)
    exact h
  apply gh_pc_ex Z real ad dc th co
  have h := gh_pc_and Z real ad dc th
    (gh_union_sim_pc Z real ad dc th @raw @clean (lift (lift na)) (lift (lift nc)) n)
    (raw n (lift (lift nb)) (lift n))
  exact h

#print axioms gh_union_sim_pc
#print axioms gh_union_edge_pc
end UltimateL.Intro.RankMarker
