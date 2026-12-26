import UltimateL_WoodinGHStepActual
import UltimateL_WoodinGHHoldLiveChild

/-! After overwriting the same coordinate with the same witness, the
shift must affect a different coordinate. This works without any external
finiteness of the assignment. -/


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

include hw map tt in
set_option maxHeartbeats 2300000 in
theorem gh_step_away (tb : M.TransitiveSet B) (wb : M.mem w B)
    (es : GhRelativeAssignments Z C w V E) (ue : M.mem u E) (uu : Rd_entry_d u u' f)
    (bf : M.IsSetFunctionFromTo J b w W) (bf' : M.IsSetFunctionFromTo J b' w W)
    (up : Senv_update_d J u i v b) (up' : Senv_update_d J u' i v b') (ne : b ≠ b') :
    ∃ n z t, M.mem n w ∧ n ≠ i ∧ M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z t f ∧ z ≠ t := by
  classical
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  have uc := map.1 E es.1 u ue
  have func := (es.2 u uc).mp ue
  apply Classical.byContradiction
  intro no
  apply ne
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K bf) (fn0_of_function_l K bf')
  intro n nw
  by_cases eq : n = i
  · subst n
    exact ⟨v,(up.2 i v).mpr (.inl ⟨rfl,rfl⟩),(up'.2 i v).mpr (.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨z,zv,nz⟩ := func.2.2 n nw
  obtain ⟨t,_,zt⟩ := emb.1.1.2.2 z (rd_entry_transitive_l map.1 uc (show Rd_entry_d n z u from nz)).2
  have same : z = t := Classical.byContradiction fun h => no ⟨n,z,t,nw,eq,zv,nz,zt,h⟩
  subst t
  have nz' := (emb.entry_l Z hw map.1 tt mc mt (map.2.2.2.1 n (tb w wb n nw)) zt uu).mp nz
  exact ⟨z,(up.2 n z).mpr (.inr ⟨eq,nz⟩),(up'.2 n z).mpr (.inr ⟨eq,nz'⟩)⟩

#print axioms gh_step_away
end UltimateL.Intro.RankMarker
