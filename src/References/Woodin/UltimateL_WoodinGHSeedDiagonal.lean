import UltimateL_WoodinGHSeedSequence

/-! The ambient model has a countable diagonal counterexample. In particular the
source-relative statement cannot be silently strengthened to ambient completeness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map rc tt seed in
set_option maxHeartbeats 3000000 in
theorem gh_seed_diagonal :
    ∃ g, M.IsSetFunctionFromTo J g w H ∧
      ∀ x, M.mem x p → ∃ i A, M.mem i w ∧ Rd_entry_d i A g ∧ ¬ M.mem x A := by
  classical
  have copy := seed
  obtain ⟨_,pc,_⟩ := copy
  obtain ⟨X,_,ultra⟩ := gh_seed_ultra Z hw map rc tt seed
  obtain ⟨e,inj⟩ := map.2.1
  obtainₛ (point) g,fn,law := ⟪i ∈ w ↦ A ∈ H | ∀ x, x ∈ A ↔ x ∈ p ∧
    ¬ rd_entry0_sat_l(x,i,e)⟫ using J
  case value =>
    intro i _
    obtainₛ A,cut := ⟪x ∈ p | ¬ rd_entry0_sat_l(x,i,e)⟫
    refine ⟨A,?_,cut,fun D h => Z.1.eq_of_same_members A D (fun x => (cut x).trans (h x).symm)⟩
    by_cases hit : ∃ x, M.mem x p ∧ Rd_entry_d x i e
    · obtain ⟨x,xp,xi⟩ := hit
      obtain ⟨D,dh,avoids⟩ := gh_seed_free Z hw map rc tt seed xp
      have eq := Z.1.eq_of_same_members A D fun a => (cut a).trans
        ((and_congr_right fun _ => not_congr
          (show Rd_entry_d a i e ↔ a = x from
            ⟨fun ai => inj.2 a x i ai xi,fun ae => ae ▸ xi⟩)).trans (avoids a).symm)
      exact eq ▸ dh
    have eq := Z.1.eq_of_same_members A p fun a => (cut a).trans
      ⟨And.left,fun ap => ⟨ap,fun ai => hit ⟨a,ap,ai⟩⟩⟩
    exact eq ▸ ultra.base.top
  refine ⟨g,fn,?_⟩
  intro x xp
  obtain ⟨i,iw,xi⟩ := inj.1.2.2 x (map.1 p pc x xp)
  obtain ⟨A,_,ia⟩ := fn.2.2 i iw
  exact ⟨i,A,iw,ia,fun xa => (((((law i A).mp ia).2 x).mp xa).2 xi)⟩

include hw map rc tt seed in
theorem gh_seed_not_cc : ¬ FilterZF.Cc_d w p H := by
  intro cc
  obtain ⟨g,fn,avoids⟩ := gh_seed_diagonal Z hw map rc tt seed
  obtain ⟨x,xp,hit⟩ := cc g (fn0_of_function_l K fn)
  obtain ⟨i,A,iw,ia,xa⟩ := avoids x xp
  exact xa (hit i A iw ia)

#print axioms gh_seed_diagonal
#print axioms gh_seed_not_cc
end UltimateL.Intro.RankMarker
