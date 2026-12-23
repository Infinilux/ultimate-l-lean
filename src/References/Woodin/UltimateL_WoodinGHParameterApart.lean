import UltimateL_WoodinGHParameterOpen
import UltimateL_WoodinGHParameterPrefix

/-! Disagreement of denotations is locally witnessed. If arbitrarily close names could agree, both values would be reals agreeing on each internal digit. -/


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

theorem gh_parameter_initial (h : GhParameterClose (M:=M) R n u v) :
    Initial (M:=M) n u v := by
  rcases h with rfl|h
  · exact fun _ _ _ => id
  exact h.2.2

include real zw in
theorem gh_parameter_apart (ne : u ≠ v) :
    ∃ n, M.mem n w ∧ M.mem z n ∧
      ∀ d, GhParameterClose (M:=M) R n u d → GhParameterClose (M:=M) R n v d → False := by
  apply Classical.byContradiction
  intro no
  have common i (iw : M.mem i w) :
      ∃ n d, M.mem i n ∧ GhParameterClose (M:=M) R n u d ∧ GhParameterClose (M:=M) R n v d := by
    obtain ⟨n,nw,zn,hin⟩ := gh_parameter_length Z real.1 zw iw
    apply Classical.byContradiction
    intro none
    exact no ⟨n,nw,zn,fun d a b => none ⟨n,d,hin,a,b⟩⟩
  have both : M.mem u R ∧ M.mem v R := by
    obtain ⟨n,d,_,one,two⟩ := common z zw
    rcases one with rfl|⟨ur,dr,_⟩
    · rcases two with eq|⟨vr,ur,_⟩
      · exact (ne eq.symm).elim
      exact ⟨ur,vr⟩
    rcases two with rfl|⟨vr,_,_⟩
    · exact ⟨ur,dr⟩
    exact ⟨ur,vr⟩
  have uf := fn0_of_function_l K ((real.2 u).mp both.1)
  have vf := fn0_of_function_l K ((real.2 v).mp both.2)
  apply ne
  apply uf.ext_l Z.1 vf
  intro i iw
  obtain ⟨n,d,hin,one,two⟩ := common i iw
  have dr : M.mem d R := one.elim (fun eq => eq ▸ both.1) (fun h => h.2.1)
  obtain ⟨a,_,ia⟩ := uf.2.1 i iw
  obtain ⟨b,_,ib⟩ := vf.2.1 i iw
  obtain rfl := ((real.2 d).mp dr).1.2 i a b
    (gh_parameter_initial one i hin a ia) (gh_parameter_initial two i hin b ib)
  exact ⟨a,ia,ib⟩

include real idx ef zw fn read in
set_option maxHeartbeats 2600000 in
theorem gh_parameter_unequal
    (code : ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
        (M.mem c B ↔ u = v)) :
    ∀ x, M.mem x R → ¬ M.mem x B → ∃ n, M.mem n w ∧
      ∀ y, M.mem y R → Initial (M:=M) n x y → ¬ M.mem y B := by
  intro c cr miss
  obtain ⟨a,b,af,bf,pair⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
  obtain ⟨u,_,au⟩ := fn.2.2 a ((real.2 a).mpr (fn0_function_l K af))
  obtain ⟨v,_,bv⟩ := fn.2.2 b ((real.2 b).mpr (fn0_function_l K bf))
  have ne : u ≠ v := fun eq => miss ((code a b c u v pair au bv).mpr eq)
  obtain ⟨n,nw,zn,apart⟩ := gh_parameter_apart Z real zw ne
  refine ⟨n,nw,?_⟩
  intro c' cr' near hit
  obtain ⟨a',b',af',bf',pair'⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c').mp cr'))
  obtain ⟨d,_,ad'⟩ := fn.2.2 a' ((real.2 a').mpr (fn0_function_l K af'))
  obtain ⟨e,_,be⟩ := fn.2.2 b' ((real.2 b').mpr (fn0_function_l K bf'))
  obtain rfl := (code a' b' c' d e pair' ad' be).mp hit
  obtain ⟨left,right⟩ := gh_pair_prefix_components Z idx af bf af' bf'
    (real.1.transitive K n nw) pair pair' near
  exact apart d (gh_parameter_prefix Z real idx ef nw zn ((read a u).mp au).2 ((read a' d).mp ad').2 left)
    (gh_parameter_prefix Z real idx ef nw zn ((read b v).mp bv).2 ((read b' d).mp be).2 right)

#print axioms gh_parameter_initial
#print axioms gh_parameter_apart
#print axioms gh_parameter_unequal
end UltimateL.Intro.RankMarker
