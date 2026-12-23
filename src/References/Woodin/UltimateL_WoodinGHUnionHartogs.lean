import UltimateL_WoodinGHUnionOrdinalSlice

/-! Closure under Hartogs successors and the limit cardinal property of the ordinal height. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


include hw in
theorem gh_union_hartogs_slice (inf : M.IsInfiniteCardinal J w κ) (hart : M.IsHartogsNumber J η κ)
    (hh : H_d J η X) (x : M.Domain) : M.mem x η ↔ M.mem x X ∧ M.IsOrdinal x := by
  have kh := (hart.2 _ inf.1.1).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  obtain ⟨I,wi⟩ := inf.2
  obtain ⟨L,kl⟩ := ZF.exists_inclusionInjection Z J (hart.1.transitive.memberSubset kh)
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw)
    ⟨hart.isCardinal Z J,ZF.exists_compositionInjection Z J wi kl⟩
  refine ⟨fun h => ⟨ZF.h_ordinal_l J Z lim hh h,hart.1.mem h⟩,?_⟩
  rintro ⟨hx,ox⟩
  obtain ⟨μ,mh,F,xf⟩ := ZF.hmem_size_l J Z ((hh _).mp hx)
  obtain ⟨G,mg⟩ := (hart.2 _ (hart.1.mem mh)).mp mh
  exact (hart.2 _ ox).mpr (ZF.exists_compositionInjection Z J xf mg)

include real idx ad dc th un in
theorem gh_union_hartogs (inf : M.IsInfiniteCardinal J w κ) (ku : M.mem κ U)
    (hart : M.IsHartogsNumber J η κ) : M.mem η U := by
  obtain ⟨X,hh⟩ := ZF.h_exists_l J Z (hart.isCardinal Z J)
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨_,ai⟩ := inf.2
  obtain ⟨d,dk,_⟩ := ai.1.2.2 o ow
  have norm := (gh_union_norm_iff Z real idx ad dc th un inf.1.1 ⟨d,dk⟩).mp ku
  exact gh_union_ordinal_slice Z real idx ad dc un
    (gh_union_hereditary_quotient Z real idx ad dc th inf norm hart hh)
    (gh_union_hartogs_slice Z real.1 inf hart hh)

include real idx ad dc th un in
theorem gh_union_limit_cardinal (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ) :
    M.IsLimitCardinal J δ := by
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  refine ⟨card,?_⟩
  intro α lt
  obtain ⟨κ,kd,inf,le,_⟩ := ZF.common_cardinal_l J Z card.1 wd lt wd
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J κ
  have hu := gh_union_hartogs Z real idx ad dc th un inf ((height _).mp kd).1 hart
  exact ⟨η,(height _).mpr ⟨hu,hart.1⟩,hart.isCardinal Z J,(hart.2 _ (card.1.mem lt)).mpr le⟩

#print axioms gh_union_hartogs_slice
#print axioms gh_union_hartogs
#print axioms gh_union_limit_cardinal
end UltimateL.Intro.RankMarker
