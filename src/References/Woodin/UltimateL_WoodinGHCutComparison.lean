import UltimateL_WoodinGHCutPrograms

/-! Only comparisons with lower endpoint at most the output rank are needed. -/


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

set_predicate GhCutLess / ghCutLess_m (η F o v x) in M :=
  ⟪∃ j ∈ η, rd_entry0_sat_l(v,j,F) ∧ ∃ k ∈ η, rd_entry0_sat_l(x,k,F) ∧ j ∈ k ∧ o ∉ j⟫

set_predicate GhCutPrior / ghCutPrior_m (w R η F P t o c x q) in M using Z :=
  ⟪∃ v ∈ R, GhCutLess(η,F,o,v,x) ∧ GhCall(w,R,P,t,c,v,q)⟫

include ord in
theorem gh_cut_prior_eq : (∃ i, M.mem i η ∧ Rd_entry_d x i F ∧
    ∃ j, M.mem j i ∧ ¬ M.mem o j ∧ GhReply Z w R F P t c j q) ↔ GhCutPrior Z w R η F P t o c x q := by
  constructor
  · rintro ⟨i,it,xi,j,ji,bnd,v,vr,vj,u,ur,h,run⟩
    exact ⟨v,vr,⟨j,ord.transitive i it j ji,vj,i,it,xi,ji,bnd⟩,u,ur,h,run⟩
  · rintro ⟨v,vr,⟨j,_,vj,i,it,xi,ji,bnd⟩,u,ur,h,run⟩
    exact ⟨i,it,xi,j,ji,bnd,v,vr,vj,u,ur,h,run⟩

variable (less : GhBinaryTest Z w R θ (GhCutLess (M := M) η F o))

include real ad dc th coord spl top eval less in
theorem gh_pc_cut_before (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (t : M.Domain) :
    GhPointclass Z w R θ (fun x => GhCutPrior Z w R η F P t o (α x) (β x) (γ x)) := by
  refine gh_pc_ex Z real ad dc th coord (body := fun x v => GhCutLess (M := M) η F o v (β x) ∧
    GhCall Z w R P t (α x) v (γ x)) ?_
  exact gh_pc_and Z real ad dc th
    (less coord.2.1 (gh_real_comp Z real nb coord.1))
    (gh_pc_call Z real ad dc th coord spl top eval (gh_real_comp Z real na coord.1)
      coord.2.1 (gh_real_comp Z real ng coord.1) t)

include real ad dc th coord spl top ord eval less in
theorem gh_pc_cut_previous (t : M.Domain) : GhBinaryTest Z w R θ
    (fun p q => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ GhTagPair Z w R t p c x ∧
      ∃ i, M.mem i η ∧ Rd_entry_d x i F ∧ ∃ j, M.mem j i ∧ ¬ M.mem o j ∧ GhReply Z w R F P t c j q) := by
  intro α β na nb
  let ok u c x := GhTagPair Z w R t (α u) c x ∧ GhCutPrior Z w R η F P t o c x (β u)
  have all : GhPointclass Z w R θ (fun u => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ ok u c x) := by
    refine gh_pc_ex Z real ad dc th coord (body := fun u c => ∃ x, M.mem x R ∧ ok u c x) ?_
    refine gh_pc_ex Z real ad dc th coord (body := fun v x => ok (l v) (r v) x) ?_
    have ll := gh_real_comp Z real coord.1 coord.1
    have rl := gh_real_comp Z real coord.2.1 coord.1
    exact gh_pc_and Z real ad dc th
      (gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na ll) rl coord.2.1 t)
      (gh_pc_cut_before Z real ad dc th coord spl top eval less rl coord.2.1
        (gh_real_comp Z real nb ll) t)
  apply gh_pc_congr Z all
  intro x _
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => (gh_cut_prior_eq Z ord).symm

include real ad dc th coord spl top ord rank eval less in
theorem gh_pc_cut_step (a b t u : M.Domain) : GhBinaryTest Z w R θ (GhCutStep Z w R η F P a b t u o) := by
  intro α β na nb
  exact gh_pc_or Z real ad dc th (gh_pc_expand Z real ad dc th coord spl top a na nb)
    (gh_pc_or Z real ad dc th (gh_pc_collect Z real ad dc th coord spl top eval b na nb)
      (gh_pc_or Z real ad dc th (gh_pc_cut_previous Z real ad dc th coord spl top ord eval less t na nb)
        (gh_pc_final Z real ad dc th coord spl top rank eval u t na nb)))

#print axioms gh_cut_prior_eq
#print axioms gh_pc_cut_before
#print axioms gh_pc_cut_previous
#print axioms gh_pc_cut_step
end UltimateL.Intro.RankMarker
