import UltimateL_WoodinGHBoundedLayerAgreement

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


/-- The universal quantifier over a proposed carrier is bounded by
that very object. Both directions are checked, including the exclusion
of spurious elements of P. No global power-set quantifier occurs. -/
set_predicate GhLayerPowerCheck / ghLayerPowerCheck_m (R L P) in M :=
  ⟪P ⊆ L ∧ (∀ B ∈ P, B ⊆ R) ∧ ∀ B ∈ L, B ⊆ R → B ∈ P⟫

theorem gh_layer_power_delta {n} (R L P : Term n) : (ghLayerPowerCheck_m R L P).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.atom ..)) (.forallMem _ (.imp (.atom ..) (.mem ..))))

theorem gh_layer_power_iff :
    GhLayerPowerCheck (M:=M) R L P ↔ GhSlidingPower (M:=M) R L P :=
  ⟨fun ⟨pl,sub,all⟩ B => ⟨fun bp => ⟨pl B bp,sub B bp⟩,fun h => all B h.1 h.2⟩,
   fun read => ⟨fun B bp => ((read B).mp bp).1,fun B bp => ((read B).mp bp).2,
     fun B bl br => (read B).mpr ⟨bl,br⟩⟩⟩

set_predicate GhLayerStrict / ghLayerStrict_m (w R T U V E d A B) in M :=
  ⟪(∃ c ∈ R, GhChartReads(w,R,T,U,V,E,d,A,B,c)) ∧
    ¬ ∃ c ∈ R, GhChartReads(w,R,T,U,V,E,d,B,A,c)⟫

theorem gh_layer_strict_delta {n} (w R T U V E d A B : Term n) :
    (ghLayerStrict_m w R T U V E d A B).IsDelta0 :=
  .conj (.existsMem _ (gh_chart_reads_delta ..)) (.neg (.existsMem _ (gh_chart_reads_delta ..)))

include Z in
theorem gh_layer_strict_iff (real : Baire_d J w R) (basis : GhBasis0_d (M:=M) w R T U V E d) :
    GhLayerStrict (M:=M) w R T U V E d A B ↔ WadgeStrict (D:=M) w R A B := by
  have valid := (gh_basis0_iff Z real).mp basis
  exact and_congr (gh_chart_iff Z valid) (not_congr (gh_chart_iff Z valid))

/-- Verification of a Wadge order type by an internally bounded
order table. H may have arbitrary junk outside P × η. -/
set_predicate GhLayerIndex / ghLayerIndex_m (w R L P η H) in M using K :=
  ⟪GhLayerPowerCheck(R,L,P) ∧ KP.ord0_sat_l(η) ∧
    (∀ B ∈ P, ∃ i ∈ η, rd_entry0_sat_l(B,i,H)) ∧
    (∀ i ∈ η, ∃ B ∈ P, rd_entry0_sat_l(B,i,H)) ∧
    ∃ T ∈ L, ∃ U ∈ L, ∃ V ∈ L, ∃ E ∈ L, ∃ d ∈ L, GhBasis0_d(w,R,T,U,V,E,d) ∧
      ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ η, ∀ j ∈ η,
        rd_entry0_sat_l(A,i,H) → rd_entry0_sat_l(B,j,H) →
          (GhLayerStrict(w,R,T,U,V,E,d,A,B) ↔ i ∈ j)⟫

theorem gh_layer_index_delta {n} (w R L P η H : Term n) :
    (ghLayerIndex_m w R L P η H).IsDelta0 := by
  refine .conj (gh_layer_power_delta ..) (.conj (KP.ord0_delta_l ..) (.conj
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (.conj
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) ?_)))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  exact .conj (ghBasis0_delta ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.iff (gh_layer_strict_delta ..) (.mem ..))))))))

def GhLayerRank (w R L P η H : M.Domain) : Prop :=
  GhSlidingPower (M:=M) R L P ∧ M.IsOrdinal η ∧
  (∀ B, M.mem B P → ∃ i, M.mem i η ∧ Rd_entry_d B i H) ∧
  (∀ i, M.mem i η → ∃ B, M.mem B P ∧ Rd_entry_d B i H) ∧
  ∀ A B i j, M.mem A P → M.mem B P → M.mem i η → M.mem j η →
    Rd_entry_d A i H → Rd_entry_d B j H → (WadgeStrict (D:=M) w R A B ↔ M.mem i j)

include Z in
/-- Soundness against the full real space. The layer need not even be
a Jensen level in this direction. -/
theorem gh_layer_index_sound (real : Baire_d J w R)
    (check : GhLayerIndex (M:=M) w R L P η H) : GhLayerRank (M:=M) w R L P η H := by
  obtain ⟨pow,ord,total,onto,T,_,U,_,V,_,E,_,d,dl,basis,cmp⟩ := check
  refine ⟨gh_layer_power_iff.mp pow,ord,total,onto,?_⟩
  intro A B i j ap bp ie je ai bj
  exact (gh_layer_strict_iff Z real basis).symm.trans (cmp A ap B bp i ie j je ai bj)

include Z in
theorem gh_layer_index_complete
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β L) (rl : M.mem R L)
    (rank : GhLayerRank (M:=M) w R L P η H) : GhLayerIndex (M:=M) w R L P η H := by
  obtain ⟨pow,ord,total,onto,cmp⟩ := rank
  obtain ⟨T,U,V,E,d,tl,ul,vl,el,dl,basis⟩ := gh_club_basis_data Z real lim tr up wb rl
  refine ⟨gh_layer_power_iff.mpr pow,ord,total,onto,T,tl,U,ul,V,vl,E,el,d,dl,basis,?_⟩
  intro A ap B bp i ie j je ai bj
  exact (gh_layer_strict_iff Z real basis).trans (cmp A B i j ap bp ie je ai bj)

#print axioms gh_layer_power_iff
#print axioms gh_layer_index_delta
#print axioms gh_layer_index_sound
#print axioms gh_layer_index_complete
end UltimateL.Intro.RankMarker
