import UltimateL_WoodinGHUnionCountLaw
import UltimateL_WoodinGHUnionTestOrigin

/-! The countable passing set keeps its injection when lifted from an arbitrary rank cut to HOD. Test failure holds on its entire relative complement. -/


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

local_alias "H₁" => hod_model_l Z
local_alias "W₁" => ZFC.models_zf_l (hod_zfc Z)
variable (d₁ : RankCut W₁)

include Z real in
theorem gh_union_read_real {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) {v r : L.Domain} (low : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (z : L.Domain) : L.mem z r ↔ M.mem (e.map z) R := by
  refine ⟨real_image Z e.inj e.full W low real,fun zr => ?_⟩
  obtain rfl := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K low.1)
  let ρ : Env L 2 := ⟨Fin.cases v (fun _ => z),fun _ => z⟩
  have read : Fn0_d v v z ↔ Fn0_d (e.map v) (e.map v) (e.map z) :=
    (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
      (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 0) (.bound 1)))
  exact (low.2 z).mpr (fn0_function_l (ZF.modelsKP W)
    (read.mpr (fn0_of_function_l K ((real.2 _).mp zr))))

local_alias "L₁" => d₁.model W₁
variable (k₁ : L₁.Models ZFC) {v₁ r₁ P₁ : L₁.Domain}
    (low : Baire_d (pairs k₁) v₁ r₁)
    (cnt : ∃ h : Nat → L₁.Domain, Function.Surjective h)
    (pc : Wd_proper_d (pairs k₁)) (tr : L₁.SatisfiesSentence traceSentence)
    (read : GhFailureSet k₁ v₁ r₁ P₁)

include cnt pc low tr read in
set_option maxHeartbeats 2400000 in
theorem gh_union_rank_failure_small :
    ∃ D : H₁.Domain, H₁.MemberSubset D r₁.val ∧
      H₁.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W₁)) D v₁.val ∧
      ∀ z, H₁.mem z r₁.val → (¬ H₁.mem z D ↔ H₁.mem z P₁.val) := by
  obtain ⟨B,⟨F,inj⟩,law⟩ := gh_union_count_pass_of_trace k₁ cnt pc low tr
  let e : FullMap L₁ H₁ := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d₁.rank) d₁.ne⟩
  refine ⟨B.val,?_,⟨F.val,image_injection_l e.map e.inj e.full inj⟩,?_⟩
  · intro z zb
    obtain ⟨u,h,rfl⟩ := (e.full B z).mp zb
    exact ((law u).mp h).1
  intro z zr
  obtain ⟨u,ur,rfl⟩ := (e.full r₁ z).mp zr
  change ¬ L₁.mem u B ↔ L₁.mem u P₁
  exact ⟨fun no => (read u).mpr ⟨ur,fun h => no ((law u).mpr ⟨ur,h⟩)⟩,
    fun p b => ((read u).mp p).2 ((law u).mp b).2⟩

#print axioms gh_union_read_real
#print axioms gh_union_rank_failure_small
end UltimateL.Intro.RankMarker
