import UltimateL_WoodinGHPathQuery
import UltimateL_WoodinGHPathOrdinal

/-! A single OD tree reads a real and an arbitrary HC name. The
indices for coding pairs of naturals come from HOD, and the query
uses no real parameter for the ordinal to be decoded. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

include Z hw in
theorem gh_path_indices : ∃ f g, Kc_index_d J w f g ∧ Od_d f ∧ Od_d g := by
  let j := ghHodIncl Z
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  obtain ⟨a,b,index⟩ := kc_index_exists_l W hv
  have eq : w = v.val := hw.eq_l Z.1 (image_omega_kp_l j.map j.inj j.full W K hv)
  subst w
  exact ⟨a.val,b.val,index.image_l W Z j.map j.inj j.full hv,
    hod_od_l a.property,hod_od_l b.property⟩

include real ad dc ez zw idx co in
set_option maxHeartbeats 2400000 in
theorem gh_path_tree (of' : Od_d f) (og : Od_d g) :
    ∃ κ P G T, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w κ ∧
      Fseq_space_d J w P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Fn0_d w w b → (Tp_projection_d J w w P G T b ↔
        ∃ q, Kh_name_d w z f g (d b) q ∧ Kh_counted_d w q ∧
          Kh_truth_d z (Kh_counted_d w) ψ (fun i => [l b,q].get i)) := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  let row (b : M.Domain) : Fin 4 → M.Domain := fun i => [f,g,l b,d b].get i
  have names : GhVariables (M:=M) w row :=
    Fin.cases (gh_real_constant Z real of' idx.fst) (Fin.cases (gh_real_constant Z real og idx.snd)
      (Fin.cases co.1 (Fin.cases co.2.1 (fun i => i.elim0))))
  obtain ⟨p,N,F,Y,pt,fs,ofF,tab,read,yes⟩ :=
    gh_projective_table Z real ad dc th ez (ghPathQuery ψ) row names
  obtain ⟨κ,Q,_,J₁,S,_,_,kt,_,pair,fin,tree,ot,_,_,_,_,proj⟩ :=
    gh_positive_of_od_table Z real ad dc th pt fs ofF tab read
  refine ⟨κ,Q,J₁,S,th.1.mem kt,pair,fin,tree,ot,fun b bf => ?_⟩
  have ar (a) (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  exact (proj b bf).trans ((yes b bf).trans (gh_path_query Z real dc ez zw idx ψ
    (ar _ (co.1.2.2 b bf)) (ar _ (co.2.1.2.2 b bf))))

#print axioms gh_path_indices
#print axioms gh_path_tree
end UltimateL.Intro.RankMarker
