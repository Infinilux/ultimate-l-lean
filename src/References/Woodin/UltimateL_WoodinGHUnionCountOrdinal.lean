import UltimateL_WoodinGHUnionSeedSample
import UltimateL_WoodinGHCountableOrdinalNorm

/-! A countable set of reals misses an ordinal value of the canonical norm. A real coding a countable ordinal in an inner model retains its actual name in the ambient model. -/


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

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


include real in
theorem gh_union_count_omits (hart : M.IsHartogsNumber J κ w)
    (fn : M.IsSetFunctionFromTo J F R κ) (dr : M.MemberSubset D R)
    (small : M.CardinalLessOrEqual J D w) :
    ∃ i, M.mem i κ ∧ ∀ y, M.mem y D → ¬ Rd_entry_d y i F := by
  obtain ⟨I,inj⟩ := small
  obtain ⟨a,id,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨L,lf,back⟩ := ZF.injection_retract_l J Z inj dr ((real.2 a).mpr id.1)
  obtain ⟨T,tf,read⟩ := ZF.exists_compositionFunction Z J lf fn
  apply Classical.byContradiction
  intro no
  have onto : M.IsSetSurjectiveOnto J T w κ := by
    intro i ik
    apply Classical.byContradiction
    intro miss
    refine no ⟨i,ik,?_⟩
    intro y yd yi
    obtain ⟨j,jw,yj⟩ := inj.1.2.2 y yd
    exact miss ⟨j,jw,(read j i).mpr ⟨jw,y,back y j yj,yi⟩⟩
  obtain ⟨G,gi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (real.1.isOrdinal K) tf onto
  exact KP.mem_irrefl_d K κ ((hart.2 κ hart.1).mpr ⟨G,gi⟩)

include real idx in
set_option maxHeartbeats 1800000 in
theorem gh_union_ordinal_name_up (zero : ∀ t, ¬ M.mem t z) {L : Structure.{0}}
    (W : L.Models ZF) (e : FullMap L M) {v r a : L.Domain}
    (lo : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (oa : L.IsOrdinal a) (sm : L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) a v) :
    ∃ y, L.mem y r ∧ GhOrdName (M:=M) w z f g (e.map y) (e.map a) := by
  obtain rfl := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K lo.1)
  obtain ⟨p,hp,pv⟩ := lo.1.1.1
  have empty (u : M.Domain) (h : M.mem u (e.map p)) : False := by
    obtain ⟨b,bp,_⟩ := (e.full p u).mp h
    exact hp b bp
  obtain rfl := Z.1.eq_of_same_members z (e.map p) fun u =>
    ⟨fun h => (zero u h).elim,fun h => (empty u h).elim⟩
  obtain ⟨f',g',ii⟩ := kc_index_exists_l W lo.1
  obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l W Z e.map e.inj e.full lo.1)
  obtain ⟨T,_,small⟩ := gh_counted_subset W lo.1 oa.transitive sm
    (show L.MemberSubset a a from fun _ h => h)
  obtain ⟨b,D,F',bin,nm⟩ := kc_object_encode_l W lo.1 pv ii small
  exact ⟨b,(lo.2 b).mpr (fn0_function_l (ZF.modelsKP W) bin.1),
    image_ordinal_l e.map e.inj e.full W.1 (fun _ => KP.mem_minimal_exists_d K) oa,
    e.map D,e.map T,e.map F',nm.image_l W Z e.map e.inj e.full⟩

#print axioms gh_union_count_omits
#print axioms gh_union_ordinal_name_up
end UltimateL.Intro.RankMarker
