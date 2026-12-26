import UltimateL_WoodinGHStepCritical

/-! Name the coordinate and the actual internally uncountable obstruction in its transitive closure. -/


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

set_option maxHeartbeats 3600000 in
set_predicate GhStepLarge / ghStepLarge_m (f B C T w V u) in M using Z, Z.1, J :=
  ⟪∃ n ∈ w, ∃ z ∈ V, ∃ t p p', rd_entry0_sat_l(n,z,u) ∧ rd_entry0_sat_l(z,t,f) ∧
    ¬ (z = t) ∧ p ∈ V ∧ GhStepCritical(C,T,f,z,p,p') ∧
    (∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,w)) ∧
    (∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,B))⟫

include hw map tt in
set_option maxHeartbeats 2500000 in
theorem gh_step_large (tb : M.TransitiveSet B) (wb : M.mem w B) (bb : Rd_entry_d B B f)
    (tv : M.TransitiveSet V) (move : GhHoldShift (M:=M) f B w V u) :
    GhStepLarge Z f B C T w V u := by
  obtain ⟨n,nw,z,zv,t,nz,zt,ne,_⟩ := move
  obtain ⟨p,p',gain⟩ := gh_step_critical Z hw map tt zt
    (fun e => ne (fun a => by rw [e]))
  have evidence := gain
  obtain ⟨⟨U,tc,pu⟩,_,_,_,_,_,_,no⟩ := evidence
  exact ⟨n,nw,z,zv,t,p,p',nz,zt,ne,tc.2.2 V tv zv p pu,gain,
    no w (map.2.2.2.1 w wb) (fun i iw => map.2.2.2.1 i (tb w wb i iw)),
    no B bb map.2.2.2.1⟩

set_option maxHeartbeats 6200000 in
set_predicate GhStepLargeLaw / ghStepLargeLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f V u, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    w ∈ B → GhHullMap(w,T,B,C,f) → Formula.satisfies_isTransitive_iff(T) →
    rd_entry0_sat_l(B,B,f) → Formula.satisfies_isTransitive_iff(V) →
    GhHoldShift(f,B,w,V,u) → GhStepLarge(f,B,C,T,w,V,u)⟫

noncomputable def ghStepLargeSentence : Sentence :=
  Sentence.ofFormula ghStepLargeLaw_m ghStepLargeLaw_m_freeClosed

set_option maxHeartbeats 3300000 in
theorem gh_step_large_derivation : Derives ZF ghStepLargeSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghStepLargeLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f V u hw tb wb map tt bb tv
  exact gh_step_large Z hw map tt tb wb bb tv

#print axioms gh_step_large
#print axioms gh_step_large_derivation
end UltimateL.Intro.RankMarker
