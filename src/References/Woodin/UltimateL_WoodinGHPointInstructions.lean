import UltimateL_WoodinGHPointEvaluation
import UltimateL_WoodinGHPointPaths

/-! Reading the expansion and collection instructions through continuous coordinates. -/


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

set_predicate GhRankLt / ghRankLt_m (η F x y) in M :=
  ⟪∃ i ∈ η, rd_entry0_sat_l(x,i,F) ∧ ∃ j ∈ η, rd_entry0_sat_l(y,j,F) ∧ i ∈ j⟫

set_predicate GhCall / ghCall_m (w R P t c v q) in M using Z :=
  ⟪∃ u ∈ R, GhTagPair(w,R,t,u,c,v) ∧ GhRun(P,c,u,q)⟫

set_predicate GhInstructionPrior / ghInstructionPrior_m (w R η F P t c x q) in M using Z :=
  ⟪∃ v ∈ R, GhRankLt(η,F,v,x) ∧ GhCall(w,R,P,t,c,v,q)⟫

include real ad dc th coord spl top in
theorem gh_pc_tagged (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (a : M.Domain) : GhPointclass Z w R θ (fun x => GhSplit Z w (α x) a (β x)) := by
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_const Z real ad dc th top (gh_real_comp Z real coord.1 na) a)
    (gh_pc_eq Z real ad dc th top (gh_real_comp Z real coord.2.1 na) nb))
  intro x xf
  have h := spl _ (na.2.2 x xf)
  change l (α x) = a ∧ r (α x) = β x ↔ _
  exact ⟨fun e => by rw [← e.1,← e.2]; exact h,fun k => gh_split_eq Z real.1 h k⟩

include real ad dc th coord spl top in
theorem gh_pc_emit (a : M.Domain) : GhBinaryTest Z w R θ (GhEmit Z w R a) := by
  intro α β na nb
  refine gh_pc_ex Z real ad dc th coord (body := fun x q => GhTagPair Z w R a (α x) (β x) q) ?_
  exact gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na coord.1)
    (gh_real_comp Z real nb coord.1) coord.2.1 a

include real ad dc th coord spl top in
theorem gh_pc_expand (a : M.Domain) :
    GhBinaryTest Z w R θ (fun p q => ∃ y, M.mem y R ∧ GhTagPair Z w R a p y q) := by
  intro α β na nb
  refine gh_pc_ex Z real ad dc th coord (body := fun x y => GhTagPair Z w R a (α x) y (β x)) ?_
  exact gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na coord.1)
    coord.2.1 (gh_real_comp Z real nb coord.1) a

include real ad dc th coord spl top eval in
theorem gh_pc_collect (b : M.Domain) : GhBinaryTest Z w R θ
    (fun p q => ∃ c, M.mem c R ∧ GhSplit Z w p b c ∧
      ∃ u, M.mem u R ∧ GhRun (M := M) P c u q) := by
  intro α β na nb
  refine gh_pc_ex Z real ad dc th coord (body := fun x c => GhSplit Z w (α x) b c ∧
    ∃ u, M.mem u R ∧ GhRun (M := M) P c u (β x)) ?_
  refine gh_pc_and Z real ad dc th
    (gh_pc_tagged Z real ad dc th coord spl top (gh_real_comp Z real na coord.1) coord.2.1 b) ?_
  refine gh_pc_ex Z real ad dc th coord (body := fun y u => GhRun (M := M) P (r y) u (β (l y))) ?_
  exact eval (gh_real_comp Z real coord.2.1 coord.1) coord.2.1
    (gh_real_comp Z real nb (gh_real_comp Z real coord.1 coord.1))

include real ad dc th coord spl top eval in
theorem gh_pc_call (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (t : M.Domain) :
    GhPointclass Z w R θ (fun x => GhCall Z w R P t (α x) (β x) (γ x)) := by
  refine gh_pc_ex Z real ad dc th coord (body := fun x u => GhTagPair Z w R t u (α x) (β x) ∧
    GhRun (M := M) P (α x) u (γ x)) ?_
  have c := gh_real_comp Z real na coord.1
  exact gh_pc_and Z real ad dc th
    (gh_pc_tag Z real ad dc th coord spl top coord.2.1 c (gh_real_comp Z real nb coord.1) t)
    (eval c coord.2.1 (gh_real_comp Z real ng coord.1))

#print axioms gh_pc_tagged
#print axioms gh_pc_emit
#print axioms gh_pc_expand
#print axioms gh_pc_collect
#print axioms gh_pc_call
end UltimateL.Intro.RankMarker
