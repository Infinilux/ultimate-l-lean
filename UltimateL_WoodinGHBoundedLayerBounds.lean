import UltimateL_WoodinGHUnionJumpBound
import UltimateL_WoodinGHUnionCofinality
import UltimateL_WoodinGHJensenBelowExit
import UltimateL_WoodinGHSteelTrangParameterCarrier
import UltimateL_WoodinGHUnionOrdinalSlice
import UltimateL_WoodinGHUnionHartogs
import UltimateL_WoodinGHUnionDegreeCut
import UltimateL_WoodinGHParameterBridge
import UltimateL_WoodinGHBoundedLayerAmbient

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {ν ρ θ δ γ : M.Domain}

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ad : AD_d J)
  (dc : Dc_d J w) (th : Theta J R θ)
  (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
  (card : M.IsCardinal J δ)
  (lim : M.IsLimitOrdinal j) (wj : M.mem w j)
  (tr : M.TransitiveSet S) (lev : Ja_d S j L) (rl : M.mem R L)
  (check : GhLayerIndex (M:=M) w R L P η H) (rw : RankedWadge (D:=M) w R Q ν W)

include Z real idx ad dc th un height card lim wj tr lev rl check rw in
set_option maxHeartbeats 1400000 in
/-- Sharp lower bound for the rank of any graph of *any* genuinely
marked ready extension of the certified layer, with the same or a
different outer seed. This is not a statement about our particular
real enumeration. -/
theorem gh_layer_marked_bounds
    (inc : M.MemberSubset L T)
    (sT : M.mem S₁ T) (sR : M.mem R S₁) (rd : GhReadyAt (M:=M) S₁ T sT)
    (tr₁ : M.TransitiveSet S₁)
    (wc : Wc_map_d R D T F)
    (read : ∀ a b, Rd_entry_d a b D ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c B)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b D ↔ M.mem u v))
    (mark : GhLiteralAnchors (M:=M) w R f g F)
    (pb : GhPresented Z w R θ B) (bs : Rd_entry_d B ρ W) :
    M.MemberSubset η ρ ∧ M.mem ρ δ ∧ M.mem η δ ∧
    (∀ Y i, M.mem Y T → Rd_entry_d Y i W → M.mem i ρ) := by
  have bd := gh_union_wadge_height Z real idx ad dc th un height rw bs pb
  obtain ⟨bq,sn⟩ := rw.2.2.1.bound_l bs
  have br := (rw.1 _).mp bq
  have choice := gh_choice_of_dc Z real.1 ⟨f,(real.2 f).mpr (fn0_function_l K idx.fst)⟩ dc
  have marked := gh_literal_anchors_mark Z real choice (wc.transitive R (inc R rl)) wc edge mark
  have above (Y i) (yt : M.mem Y T) (yi : Rd_entry_d Y i W) : M.mem i ρ := by
    obtain ⟨yq,in'⟩ := rw.2.2.1.bound_l yi
    exact (rw.2.2.2.2 Y yq B bq i in' ρ sn yi bs).mp
      (gh_marked_strict_above_level Z real idx choice wc edge read marked sT sR rd tr₁ br yt)
  have notin : ¬ M.mem ρ η := fun se => KP.mem_irrefl_d K ρ
    (above B ρ (inc _ ((gh_layer_ambient_cut Z real ad lim wj tr lev rl check rw bs).mpr se)) bs)
  have oe := (gh_layer_index_sound Z real check).2.1
  rcases KP.ordinal_trichotomy_l K oe (rw.2.1.mem sn) with eq|lt|gt
  · subst η
    exact ⟨fun _ => id,bd,bd,above⟩
  · exact ⟨(rw.2.1.mem sn).transitive _ lt,bd,card.1.transitive ρ bd η lt,above⟩
  · exact (notin gt).elim

include Z real idx ad dc th un height in
/-- Native presentation also constrains the *ordinal* height of the
outer ready layer, independently of any rank argument. -/
theorem gh_layer_native_outer_bound
    (jt : Ja_d S b T) (st : M.mem S T) (rd : GhReadyAt (M:=M) S T st)
    (native : GhNativeCarrier Z w R θ f g T) : M.mem b δ := by
  have qc := (gh_parameter_carrier_iff Z real idx).mpr
    (gh_steel_trang_carrier_of_native Z real ad dc th idx native)
  obtain ⟨_,_,_,wc,_⟩ := gh_parameter_unquotient Z real idx qc
  exact (height b).mpr ⟨gh_union_ordinal_slice Z real idx ad dc un qc
    (gh_native_jensen_ready_height Z jt wc.transitive st rd).2,jt.1⟩

#print axioms gh_layer_marked_bounds
#print axioms gh_layer_native_outer_bound
end UltimateL.Intro.RankMarker
