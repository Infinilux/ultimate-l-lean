import UltimateL_WoodinGHBoundedLayerCompress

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


include Z in
/-- An external ordinal collapse of an internal comparison is a genuine
element of the Ready level whenever the full length is below its height.
The domain need only belong to the level, not to its seed. -/
theorem gh_layer_table_inside (tr : M.TransitiveSet S) (lev : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (pu : M.mem P U) (eb : M.mem η β)
    (fn : M.IsSetFunctionFromTo J F P η) (onto : M.IsSetSurjectiveOnto J F P η)
    (cu : M.mem C U) (cmp : ∀ x y, M.mem x P → M.mem y P →
      (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) : M.mem F U := by
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  obtain ⟨G,gu,read⟩ := gh_sliding_prefix_inside Z (lev.1.mem eb) fn onto cmp tr lim lev ht cross
    pu cu eb (fun _ => id)
  exact gh_sliding_trim Z lim tr lev pu ((ht η).mp eb).1 gu fn read

include Z in
theorem gh_layer_power_inside (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (lim : M.IsLimitOrdinal β) (ru : M.mem R U) (lu : M.mem L U)
    (pow : GhSlidingPower (M:=M) R L P) : M.mem P U := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ ghSlidingSubset_m (.bound 1) .newest
    delta0 := deltaₛ .atom _ _ _ }
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  obtain ⟨Q,qu,read⟩ := plain_jensen_limit_separation Z lim tr lev lu φ ρ (fun _ => ru)
  have eq : Q = P := by
    apply Z.1.eq_of_same_members
    intro Y
    rw [read,pow]
    simp only [φ,schema_read,ghSlidingSubset_sat_l]
    rfl
  exact eq ▸ qu

include Z in
theorem gh_layer_rank_unique
    (idx : GhLayerRank (M:=M) w R L P η H) (ap : M.mem A P) (ie : M.mem i η)
    (je : M.mem j η) (ai : Rd_entry_d A i H) (aj : Rd_entry_d A j H) : i = j := by
  have bad : ¬ WadgeStrict (D:=M) w R A A := fun h => h.2 h.1
  rcases KP.ordinal_trichotomy_l K (idx.2.1.mem ie) (idx.2.1.mem je) with eq|ij|ji
  · exact eq
  · exact (bad ((idx.2.2.2.2 A A i j ap ap ie je ai aj).mpr ij)).elim
  · exact (bad ((idx.2.2.2.2 A A j i ap ap je ie aj ai).mpr ji)).elim

include Z in
set_option maxHeartbeats 1700000 in
/-- Reconstruct the *whole* certified rank table in the outer level.
The old H may contain junk, and is not assumed to belong to that level.
The rebuilt F is a genuine function. -/
theorem gh_layer_index_inside
    (real : Baire_d J w R) (tr : M.TransitiveSet S)
    (lev : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (ru : M.mem R U) (lu : M.mem L U) (eb : M.mem η β)
    (check : GhLayerIndex (M:=M) w R L P η H) :
    M.mem P U ∧ ∃ F, M.mem F U ∧ M.IsSetFunctionFromTo J F P η ∧
      GhLayerIndex (M:=M) w R L P η F := by
  have rank := gh_layer_index_sound Z real check
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have pu := gh_layer_power_inside Z tr lev lim ru lu rank.1
  obtain ⟨pow,oe,_,_,T,tl,Q,ql,V,vl,E,el,d,dl,b0,_⟩ := check
  have basis := (gh_basis0_iff Z real).mp b0
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) ru
  obtain ⟨C,cu,table⟩ := gh_sliding_order Z basis lim tr lev ru
    ⟨wu,tu L lu T tl,tu L lu Q ql,tu L lu V vl,tu L lu E el,tu L lu d dl⟩ pu
  obtainₛ (point) F,fn,read := ⟪Y ∈ P ↦ i ∈ η | rd_entry0_sat_l(Y,i,H) ∧ i ∈ η⟫ using J
  case total =>
    intro Y yp
    obtain ⟨i,ie,yi⟩ := rank.2.2.1 Y yp
    exact ⟨i,yi,ie⟩
  case unique =>
    intro Y yp i j ai aj
    exact gh_layer_rank_unique Z rank yp ai.2 aj.2 ai.1 aj.1
  have onto : M.IsSetSurjectiveOnto J F P η := by
    intro i ie
    obtain ⟨Y,yp,yi⟩ := rank.2.2.2.1 i ie
    exact ⟨Y,yp,(read Y i).mpr ⟨yp,yi,ie⟩⟩
  have compare A B i j (ap : M.mem A P) (bp : M.mem B P) (ie : M.mem i η) (je : M.mem j η)
      (ai : Rd_entry_d A i F) (bj : Rd_entry_d B j F) :
      WadgeStrict (D:=M) w R A B ↔ M.mem i j :=
    rank.2.2.2.2 A B i j ap bp ie je ((read A i).mp ai).2.1 ((read B j).mp bj).2.1
  have cmp Y B (yp : M.mem Y P) (bp : M.mem B P) :
      Rd_entry_d Y B C ↔ GhRankLt (M:=M) η F Y B := by
    obtain ⟨i,ie,yi⟩ := fn.2.2 Y yp
    obtain ⟨j,je,bj⟩ := fn.2.2 B bp
    refine (table Y B yp bp).trans ⟨fun h => ⟨i,ie,yi,j,je,bj,
      (compare Y B i j yp bp ie je yi bj).mp h⟩,?_⟩
    rintro ⟨s,se,ys,t,te,bt,st⟩
    exact (compare Y B s t yp bp se te ys bt).mpr st
  have fu := gh_layer_table_inside Z tr lev su ready pu eb fn onto cu cmp
  refine ⟨pu,F,fu,fn,pow,oe,fn.2.2,onto,T,tl,Q,ql,V,vl,E,el,d,dl,b0,?_⟩
  intro A ap B bp i ie j je ai bj
  exact (gh_layer_strict_iff Z real b0).trans (compare A B i j ap bp ie je ai bj)

#print axioms gh_layer_table_inside
#print axioms gh_layer_power_inside
#print axioms gh_layer_rank_unique
#print axioms gh_layer_index_inside
end UltimateL.Intro.RankMarker
