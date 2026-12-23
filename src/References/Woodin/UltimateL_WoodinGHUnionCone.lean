import UltimateL_WoodinGHUnionHereditaryLaw
import UltimateL_WoodinGHSteelTrangOldThreshold
import UltimateL_WoodinGHConeSeedClosure

/-! Every set outside SCS gives an actual real surjection onto the entire quotient height in its own seed model. -/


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

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

include real idx ad dc th un height card in
set_option maxHeartbeats 2400000 in
theorem gh_union_cone_norm (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (miss : ¬ GhPresented Z w R θ B) : GhSeedNormAt Z R S δ := by
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  apply gh_cone_seed_norm Z real finite t card.1 ⟨w,wd⟩
  intro i id
  obtain ⟨o,od,oc,io⟩ := (gh_union_limit_cardinal Z real idx ad dc th un height card).2 i id
  obtain ⟨η,ord,su⟩ := KP.ordinal_successor_l K oc.1
  obtain ⟨F,Y,fn,onto,yp,test⟩ := gh_union_successor_norm Z real idx ad dc th un oc.1 su
    ((height _).mp od).1
  have yr := (gh_two_suslin_of_presented Z real ad dc th yp).1
  have strict := gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad)
    yr br (fun r => miss (gh_presented_down Z real ad dc th finite yp r))
  refine ⟨η,F,o,Y,ord,fn,onto,su.predecessor_mem,io,
    (gh_signed_iff_either_reduces Z real finite yr).mpr (.inl strict.1),?_⟩
  intro p rp a ra b rb split
  rw [test p rp a ra b rb split]
  constructor
  · rintro ⟨j,jh,aj,k,kh,bk,jk⟩
    refine ⟨j,jh,aj,k,kh,bk,jk,?_⟩
    intro oj
    rcases (su j).mp jh with jo|eq
    · exact KP.mem_irrefl_d K o (oc.1.transitive _ jo _ oj)
    exact KP.mem_irrefl_d K o ((eq o).mp oj)
  rintro ⟨j,jh,aj,k,kh,bk,jk,_⟩
  exact ⟨j,jh,aj,k,kh,bk,jk⟩

include real idx ad dc th un height card seed bound in
theorem gh_union_theta_above (ar : M.MemberSubset A R) (name : La_d S A)
    (miss : ¬ GhPresented Z w R θ A) : M.mem δ β := by
  obtain ⟨T,t⟩ := seed_exists Z A R
  obtain ⟨F,ft,fn,onto⟩ := gh_union_cone_norm Z real idx ad dc th un height card ar t miss
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨b,rfl,bt⟩ := bound
  exact (gh_seed_norm_at_iff_internal_theta Z seed card.1 ⟨w,wd⟩ bt).mp
    ⟨F,gh_real_seed_monotone_param Z seed name t ft,fn,onto⟩

#print axioms gh_union_cone_norm
#print axioms gh_union_theta_above
end UltimateL.Intro.RankMarker
