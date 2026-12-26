import UltimateL_WoodinGHUnionDigit

/-! Continuous response codes and the Wadge comparison of the real sections of a fixed SCS relation. -/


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

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable {m₀ : M.Domain → M.Domain} (zw : M.mem z w)
    (out : ∀ x, Fn0_d w w x → Rd_entry_d z (m₀ x) x)

def GhUnionModulus (R L c x y i n : M.Domain) : Prop :=
  ∀ u, M.mem u R → ∀ v, M.mem v R → GhRun (M:=M) L c u v →
    Initial (M:=M) n x u → MatchAt (M:=M) i y v

def GhUnionContinuous (w R L c : M.Domain) : Prop :=
  ∀ x, M.mem x R → ∀ y, M.mem y R → GhRun (M:=M) L c x y →
    ∀ i, M.mem i w → ∃ n, M.mem n w ∧ GhUnionModulus (M:=M) R L c x y i n

def GhUnionReduction (w R L P a b : M.Domain) : Prop :=
  ∃ c, M.mem c R ∧ GhUnionContinuous (M:=M) w R L c ∧
    ∀ x, M.mem x R → ∀ y, M.mem y R → GhRun (M:=M) L c x y →
      (Rd_entry_d a x P ↔ Rd_entry_d b y P)

variable (ev : GhResponseTest Z w R θ L)

include real ad dc th zw out ev in
set_option maxHeartbeats 2300000 in
theorem gh_union_modulus_pc {a b c i n} (na : GhRealName (M:=M) w a)
    (nb : GhRealName (M:=M) w b) (nc : GhRealName (M:=M) w c)
    (ni : GhRealName (M:=M) w i) (nn : GhRealName (M:=M) w n) :
    GhPointclass Z w R θ (fun t => GhUnionModulus (M:=M) R L (c t) (a t) (b t) (m₀ (i t)) (m₀ (n t))) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have ll := gh_real_comp Z real co.1 co.1
  have u := gh_real_comp Z real co.2.1 co.1
  have hit := ev (gh_real_comp Z real nc ll) u co.2.1
  have pref := gh_union_initial_pc Z real ad dc th zw out (gh_real_comp Z real nn ll)
    (gh_real_comp Z real na ll) u
  have digit := gh_union_digit_pc Z real ad dc th zw out (gh_real_comp Z real ni ll)
    (gh_real_comp Z real nb ll) co.2.1
  unfold GhUnionModulus
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_all Z real ad dc th co
  exact gh_pc_imp Z real ad dc th hit (gh_pc_imp Z real ad dc th pref digit)

include real ad dc th ev in
set_option maxHeartbeats 2200000 in
theorem gh_union_continuous_pc {c} (nc : GhRealName (M:=M) w c) :
    GhPointclass Z w R θ (fun t => GhUnionContinuous (M:=M) w R L (c t)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨head,out⟩ := gh_digit_read zw
  have ll := gh_real_comp Z real co.1 co.1
  have x := gh_real_comp Z real co.2.1 co.1
  have cc := gh_real_comp Z real nc ll
  unfold GhUnionContinuous
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th (ev cc x co.2.1)
  apply gh_pc_all_nat Z real ad dc th zw co out
  apply gh_pc_exists_nat Z real ad dc th zw co out
  have mod' := gh_union_modulus_pc Z real ad dc th zw out @ev (gh_real_comp Z real x ll)
    (gh_real_comp Z real co.2.1 ll) (gh_real_comp Z real cc ll) x co.2.1
  exact mod'

include real ad dc th ev in
set_option maxHeartbeats 2100000 in
theorem gh_union_reduction_pc (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P)) :
    GhBinaryTest Z w R θ (GhUnionReduction (M:=M) w R L P) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro a b na nb
  have ll := gh_real_comp Z real co.1 co.1
  have lll := gh_real_comp Z real ll co.1
  have x := gh_real_comp Z real co.2.1 co.1
  have hit := ev (gh_real_comp Z real co.2.1 ll) x co.2.1
  have left := ep (gh_real_comp Z real na lll) x
  have right := ep (gh_real_comp Z real nb lll) co.2.1
  unfold GhUnionReduction
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_and Z real ad dc th (gh_union_continuous_pc Z real ad dc th @ev co.2.1)
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_all Z real ad dc th co
  exact gh_pc_imp Z real ad dc th hit (gh_pc_iff Z real ad dc th left right)

#print axioms gh_union_modulus_pc
#print axioms gh_union_continuous_pc
#print axioms gh_union_reduction_pc
end UltimateL.Intro.RankMarker
