import UltimateL_WoodinGHNormalize
import UltimateL_WoodinGHSliceReads

/-! The pointclass of arbitrary homogeneous presentations on alphabets below Theta. -/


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

def GhPointclass (w R θ : M.Domain) (h : M.Domain → Prop) : Prop :=
  ∃ E, GhPresented Z w R θ E ∧ ∀ x, Fn0_d w w x → (M.mem x E ↔ h x)

theorem gh_pc_congr (p : GhPointclass Z w R θ h) (eq : ∀ x, Fn0_d w w x → (h x ↔ k x)) :
    GhPointclass Z w R θ k := by
  obtain ⟨A,ha,read⟩ := p
  exact ⟨A,ha,fun x xf => (read x xf).trans (eq x xf)⟩

include real ad dc th in
theorem gh_pc_not (p : GhPointclass Z w R θ h) :
    GhPointclass Z w R θ (fun x => ¬ h x) := by
  obtain ⟨A,ha,read⟩ := p
  obtainₛ B,b := ⟪x ∈ R | x ∉ A⟫
  exact ⟨B,(gh_plain_complement Z real ad dc th ha b).1,fun x xf => (b x).trans
    ((and_iff_right ((real.2 x).mpr (fn0_function_l K xf))).trans (not_congr (read x xf)))⟩

include real ad dc th index in
set_option maxHeartbeats 1600000 in
theorem gh_pc_above (yes : GhPointclass Z w R θ h) :
    ∃ b, M.mem b θ ∧ ∀ r, M.mem r θ → M.MemberSubset b r →
      ∃ W, GhPresentation (M := M) w r I W ∧
        ∀ x, Fn0_d w w x → (GhAccept (M := M) w r W x ↔ ¬ h x) := by
  obtain ⟨A,⟨P,pt,I',F,idx,pres,law⟩,read⟩ := yes
  obtain rfl := Z.1.eq_of_same_members I I' fun s => (index s).trans (idx s).symm
  obtain ⟨C,tab⟩ := pres.1
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have pk := ok.transitive ν vk P pv
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok pres.2.1
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  refine ⟨p,small,?_⟩
  intro r _ pr
  have large : GhAlphabet Z w P κ F r := by
    intro s n U nw sf su
    obtain ⟨X,G,δ,q,xs,quo,bnd⟩ := alpha s n U nw sf su
    exact ⟨X,G,δ,q,xs,quo,fun i hit => pr i (bnd i hit)⟩
  obtain ⟨W,h',_,flip,_⟩ :=
    gh_local_flip Z hw dc wk reg weak (th.1.mem pt) pk index pair space pres large
  refine ⟨W,h',fun x xf => (flip x xf).trans (not_congr ?_)⟩
  exact ((law x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))).symm.trans (read x xf)

#print axioms gh_pc_congr
#print axioms gh_pc_not
#print axioms gh_pc_above
end UltimateL.Intro.RankMarker
