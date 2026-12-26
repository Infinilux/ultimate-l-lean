import UltimateL_WoodinGHParameterMap
import UltimateL_WoodinGHParameterTree

/-! The tag and every small value stabilize after one digit. The real-valued tags preserve any prescribed initial segment of the payload. -/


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

def GhParameterWindow (w n u : M.Domain) : Prop :=
  ∀ i j, M.mem i w → KPair_d M u i j → M.mem i n

include Z hw zw in
theorem gh_parameter_window (u : M.Domain) :
    ∃ n, M.mem n w ∧ M.mem z n ∧ GhParameterWindow (M:=M) w n u := by
  obtain ⟨a,za,aw⟩ := hw.1.2 z zw
  by_cases hit : ∃ i j, M.mem i w ∧ KPair_d M u i j
  · obtain ⟨i,j,iw,pair⟩ := hit
    obtain ⟨b,ib,bw⟩ := hw.1.2 i iw
    have ow := hw.isOrdinal K
    have both : ∃ n, M.mem n w ∧ M.mem z n ∧ M.mem i n := by
      rcases KP.ordinal_trichotomy_l K (ow.mem aw) (ow.mem bw) with rfl|lt|gt
      · exact ⟨a,aw,za.predecessor_mem,ib.predecessor_mem⟩
      · exact ⟨b,bw,(ow.mem bw).transitive a lt z za.predecessor_mem,ib.predecessor_mem⟩
      exact ⟨a,aw,za.predecessor_mem,(ow.mem aw).transitive b gt i ib.predecessor_mem⟩
    obtain ⟨n,nw,zn,in'⟩ := both
    exact ⟨n,nw,zn,fun k _ _ other => (J.injective pair other).1 ▸ in'⟩
  exact ⟨a,aw,za.predecessor_mem,fun i j iw pair => (hit ⟨i,j,iw,pair⟩).elim⟩

def GhParameterClose (R n u v : M.Domain) : Prop :=
  u = v ∨ M.mem u R ∧ M.mem v R ∧ Initial (M:=M) n u v

include real idx ef in
set_option maxHeartbeats 2300000 in
theorem gh_parameter_prefix (nw : M.mem n w) (zn : M.mem z n)
    (left : GhParameterName (M:=M) w R f g E z o x u)
    (right : GhParameterName (M:=M) w R f g E z o y v) (near : Initial (M:=M) n x y) :
    GhParameterClose (M:=M) R n u v := by
  have rf d (dr : M.mem d R) := fn0_of_function_l K ((real.2 d).mp dr)
  obtain ⟨a,ar,b,br,t,_,pair,zt,top,lit,small⟩ := left
  obtain ⟨a',ar',b',br',t',_,pair',zt',top',lit',small'⟩ := right
  obtain ⟨one,two⟩ := gh_pair_prefix_components Z idx (rf _ ar) (rf _ br) (rf _ ar') (rf _ br')
    (real.1.transitive K n nw) pair pair' near
  obtain rfl := ((real.2 a').mp ar').1.2 _ _ _ (one z zn t zt) zt'
  by_cases tz : t = z
  · exact .inl ((top tz).trans (top' tz).symm)
  by_cases to' : t = o
  · obtain rfl := lit to'
    obtain rfl := lit' to'
    exact .inr ⟨br,br',two⟩
  obtain ⟨i,zi,iu⟩ := small tz to'
  obtain ⟨j,zj,jv⟩ := small' tz to'
  obtain rfl := ((real.2 b').mp br').1.2 _ _ _ (two z zn i zi) zj
  exact .inl ((fn0_function_l K ef).1.2 _ _ _ iu jv)

#print axioms gh_parameter_window
#print axioms gh_parameter_prefix
end UltimateL.Intro.RankMarker
