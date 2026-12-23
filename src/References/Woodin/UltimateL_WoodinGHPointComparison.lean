import UltimateL_WoodinGHPointInstructions

/-! Program instructions use only strict comparison of the real ranks. -/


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

include ord in
theorem gh_instruction_prior_eq : (∃ i, M.mem i η ∧ Rd_entry_d x i F ∧
    ∃ j, M.mem j i ∧ GhReply Z w R F P t c j q) ↔ GhInstructionPrior Z w R η F P t c x q := by
  constructor
  · rintro ⟨i,it,xi,j,ji,v,vr,vj,u,ur,h,run⟩
    exact ⟨v,vr,⟨j,ord.transitive i it j ji,vj,i,it,xi,ji⟩,u,ur,h,run⟩
  · rintro ⟨v,vr,⟨j,_,vj,i,it,xi,ji⟩,u,ur,h,run⟩
    exact ⟨i,it,xi,j,ji,v,vr,vj,u,ur,h,run⟩

include rank in
theorem gh_final_eq : (∃ i, M.mem i η ∧ GhReply Z w R F P t c i q) ↔
    ∃ v, M.mem v R ∧ GhCall Z w R P t c v q := by
  constructor
  · rintro ⟨_,_,v,vr,_,call⟩
    exact ⟨v,vr,call⟩
  · rintro ⟨v,vr,call⟩
    obtain ⟨i,it,vi⟩ := rank.2.2 v vr
    exact ⟨i,it,v,vr,vi,call⟩

include real ad dc th coord spl top eval cmp in
theorem gh_pc_before (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (t : M.Domain) :
    GhPointclass Z w R θ (fun x => GhInstructionPrior Z w R η F P t (α x) (β x) (γ x)) := by
  refine gh_pc_ex Z real ad dc th coord (body := fun x v => GhRankLt (M := M) η F v (β x) ∧
    GhCall Z w R P t (α x) v (γ x)) ?_
  exact gh_pc_and Z real ad dc th
    (cmp coord.2.1 (gh_real_comp Z real nb coord.1))
    (gh_pc_call Z real ad dc th coord spl top eval (gh_real_comp Z real na coord.1)
      coord.2.1 (gh_real_comp Z real ng coord.1) t)

include real ad dc th coord spl top ord eval cmp in
theorem gh_pc_previous (t : M.Domain) : GhBinaryTest Z w R θ
    (fun p q => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ GhTagPair Z w R t p c x ∧
      ∃ i, M.mem i η ∧ Rd_entry_d x i F ∧ ∃ j, M.mem j i ∧ GhReply Z w R F P t c j q) := by
  intro α β na nb
  let ok u c x := GhTagPair Z w R t (α u) c x ∧ GhInstructionPrior Z w R η F P t c x (β u)
  have all : GhPointclass Z w R θ (fun u => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ ok u c x) := by
    refine gh_pc_ex Z real ad dc th coord (body := fun u c => ∃ x, M.mem x R ∧ ok u c x) ?_
    refine gh_pc_ex Z real ad dc th coord (body := fun v x => ok (l v) (r v) x) ?_
    have ll := gh_real_comp Z real coord.1 coord.1
    have rl := gh_real_comp Z real coord.2.1 coord.1
    exact gh_pc_and Z real ad dc th
      (gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na ll) rl coord.2.1 t)
      (gh_pc_before Z real ad dc th coord spl top eval cmp rl coord.2.1
        (gh_real_comp Z real nb ll) t)
  apply gh_pc_congr Z all
  intro x _
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => (gh_instruction_prior_eq Z ord).symm

include real ad dc th coord spl top rank eval in
theorem gh_pc_final (u t : M.Domain) : GhBinaryTest Z w R θ
    (fun p q => ∃ c, M.mem c R ∧ GhSplit Z w p u c ∧ ∃ i, M.mem i η ∧ GhReply Z w R F P t c i q) := by
  intro α β na nb
  refine gh_pc_ex Z real ad dc th coord (body := fun x c => GhSplit Z w (α x) u c ∧
    ∃ i, M.mem i η ∧ GhReply Z w R F P t c i (β x)) ?_
  refine gh_pc_and Z real ad dc th
    (gh_pc_tagged Z real ad dc th coord spl top (gh_real_comp Z real na coord.1) coord.2.1 u) ?_
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord
    (body := fun y v => GhCall Z w R P t (r y) v (β (l y)))
    (gh_pc_call Z real ad dc th coord spl top eval (gh_real_comp Z real coord.2.1 coord.1)
      coord.2.1 (gh_real_comp Z real nb (gh_real_comp Z real coord.1 coord.1)) t))
  exact fun _ _ => (gh_final_eq Z rank).symm

include real ad dc th coord spl top ord rank eval cmp in
theorem gh_pc_go (a b t u : M.Domain) : GhBinaryTest Z w R θ (GhGo Z w R η F P a b t u) := by
  intro α β na nb
  exact gh_pc_or Z real ad dc th (gh_pc_expand Z real ad dc th coord spl top a na nb)
    (gh_pc_or Z real ad dc th (gh_pc_collect Z real ad dc th coord spl top eval b na nb)
      (gh_pc_or Z real ad dc th (gh_pc_previous Z real ad dc th coord spl top ord eval cmp t na nb)
        (gh_pc_final Z real ad dc th coord spl top rank eval u t na nb)))

#print axioms gh_instruction_prior_eq
#print axioms gh_final_eq
#print axioms gh_pc_before
#print axioms gh_pc_previous
#print axioms gh_pc_final
#print axioms gh_pc_go
end UltimateL.Intro.RankMarker
