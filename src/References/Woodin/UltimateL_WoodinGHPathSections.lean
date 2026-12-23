import UltimateL_WoodinGHPathTree

/-! An ordinal-indexed family given by one HC formula. If the
outputs at ordinals below a countable bound fit into one countable
set, each of them is OD. A real coding the bound is never needed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

include real ad dc ez zw in
set_option maxHeartbeats 2700000 in
theorem gh_path_sections (ord : M.IsOrdinal δ) (narrow : M.CardinalLessOrEqual J δ w)
    (typed : ∀ y c, M.mem y R → Kh_counted_d w c →
      Kh_truth_d z (Kh_counted_d w) ψ (fun i => [y,c].get i) → M.IsOrdinal c)
    {D : M.Domain} (small : M.CardinalLessOrEqual J D w)
    (cover : ∀ y c, M.mem y R → M.mem c δ →
      Kh_truth_d z (Kh_counted_d w) ψ (fun i => [y,c].get i) → M.mem y D)
    (xr : M.mem x R) (qd : M.mem q δ) (qh : Kh_counted_d w q)
    (ok : Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i)) : Od_d x := by
  obtain ⟨f,g,index,of',og⟩ := gh_path_indices Z real.1
  obtain ⟨l,d,coords⟩ := gh_coordinates Z real
  obtain ⟨κ,P,G,T,ok',pr,words,_,ot,tree⟩ :=
    gh_path_tree Z real ad dc coords ez zw index ψ of' og
  obtain ⟨u,r,uf,name,rf,rank⟩ := gh_path_ordinal_name Z real.1 zw index ord narrow qd
  obtain ⟨b,bf,bx,bu⟩ := coords.2.2 x u (fn0_of_function_l K ((real.2 x).mp xr)) uf
  subst x
  subst u
  have hit := (tree b bf).mpr ⟨q,name,qh,ok⟩
  refine gh_path_bound_count Z real dc pr words coords ok' ord ot of' og small ?_ hit rf rank
  intro v s vt sf ranks
  have vf := fn0_of_function_l K vt.choose_spec.2.2.1
  have yr := (real.2 (l v)).mpr (fn0_function_l K (coords.1.2.2 _ vf))
  obtain ⟨c,nc,ch,test⟩ := (tree v vf).mp vt
  exact cover _ c yr (gh_path_ordinal_bound Z ord (typed _ c yr ch test) nc sf ranks) test

#print axioms gh_path_sections
end UltimateL.Intro.RankMarker
