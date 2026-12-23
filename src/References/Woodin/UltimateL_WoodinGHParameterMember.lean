import UltimateL_WoodinGHParameterPrefix

/-! A real can occur only in the top layer. For a potential member of a literal real, at most one additional coordinate is needed. -/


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

variable (range : GhDigitRange (M:=M) w C) (ef : Fn0_d w C E)
  (onto : M.IsSetSurjectiveOnto J E w C)
  (zw : M.mem z w) (ow : M.mem o w) (zo : z ≠ o)

variable (out : ∀ x, M.mem x R → ¬ M.mem x C)
  (law : ∀ u, M.mem u T ↔ u = R ∨ M.mem u R ∨ M.mem u C)
  (fn : M.IsSetFunctionFromTo J F R T)
  (read : ∀ x u, Rd_entry_d x u F ↔ M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u)

include real in
theorem gh_parameter_test_digit (win : GhParameterWindow (M:=M) w n u)
    (vr : M.mem v R) (_vr' : M.mem v' R) (near : Initial (M:=M) n v v') :
    M.mem u v → M.mem u v' := by
  intro uv
  obtain ⟨i,iw,j,_,pair⟩ := (fn0_of_function_l K ((real.2 v).mp vr)).1 u uv
  obtain ⟨p,pair',pv⟩ := near i (win i j iw pair) j ⟨u,pair,uv⟩
  exact kpair_unique_l M Z.1 pair' pair ▸ pv

include real range out law in
theorem gh_parameter_literal (ur : M.mem u R) (vt : M.mem v T) :
    M.mem u v ↔ v = R := by
  refine ⟨?_,fun eq => eq.symm ▸ ur⟩
  intro uv
  rcases (law v).mp vt with eq|vr|vc
  · exact eq
  · exact (out u ur (range.2 v (fn0_of_function_l K ((real.2 v).mp vr)) u uv)).elim
  exact (out u ur (range.1 v vc u uv)).elim

include real range out law in
theorem gh_parameter_member (nw : M.mem n w) (win : GhParameterWindow (M:=M) w n u)
    (vt : M.mem v T) (vt' : M.mem v' T)
    (one : GhParameterClose (M:=M) R n u u') (two : GhParameterClose (M:=M) R n v v') :
    M.mem u v ↔ M.mem u' v' := by
  rcases one with rfl|⟨ur,ur',_⟩
  · rcases two with rfl|⟨vr,vr',near⟩
    · exact Iff.rfl
    have back : Initial (M:=M) n v' v := by
      intro i hin j ij
      obtain ⟨k,_,ik⟩ := ((real.2 v).mp vr).2.2 i (real.1.transitive K n nw i hin)
      obtain rfl := ((real.2 v').mp vr').1.2 i j k ij (near i hin k ik)
      exact ik
    exact ⟨gh_parameter_test_digit Z real win vr vr' near,gh_parameter_test_digit Z real win vr' vr back⟩
  refine (gh_parameter_literal Z real range out law ur vt).trans (Iff.trans ?_
    (gh_parameter_literal Z real range out law ur' vt').symm)
  rcases two with rfl|⟨vr,vr',_⟩
  · exact Iff.rfl
  exact iff_of_false (fun eq => KP.mem_irrefl_d K R (eq ▸ vr)) (fun eq => KP.mem_irrefl_d K R (eq ▸ vr'))

#print axioms gh_parameter_test_digit
#print axioms gh_parameter_literal
#print axioms gh_parameter_member
end UltimateL.Intro.RankMarker
