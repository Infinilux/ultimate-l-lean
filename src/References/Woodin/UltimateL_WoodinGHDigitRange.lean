import UltimateL_WoodinGHInputTest
import YesMetaZFC.SetTheory.CumulativeOmega

/-! One OD enumeration of a transitive set containing the members
of every real. We only need the image of HOD's V_ω. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w C d : M.Domain}

include Z in
theorem gh_enumerate_small (dc : M.mem d C) (le : M.CardinalLessOrEqual J C w) :
    ∃ E, Fn0_d w C E ∧ ∀ a, M.mem a C → ∃ i, M.mem i w ∧ Rd_entry_d i a E := by
  obtain ⟨G,g⟩ := le
  obtainₛ (point) E,ef,read := ⟪i ∈ w ↦ a ∈ C |
    (a ∈ C ∧ rd_entry0_sat_l(a,i,G)) ∨ ((¬ ∃ b ∈ C, rd_entry0_sat_l(b,i,G)) ∧ GhEqual(a,d))⟫ using J
  case value =>
    intro i _
    by_cases hit : ∃ a, M.mem a C ∧ Rd_entry_d a i G
    · obtain ⟨a,ac,ai⟩ := hit
      refine ⟨a,ac,.inl ⟨ac,ai⟩,?_⟩
      rintro b (h|h)
      · exact g.2 _ _ _ ai h.2
      · exact (h.1 ⟨a,ac,ai⟩).elim
    · refine ⟨d,dc,.inr ⟨hit,rfl⟩,?_⟩
      rintro b (h|h)
      · exact (hit ⟨b,h⟩).elim
      · exact Eq.symm h.2
  refine ⟨E,fn0_of_function_l K ef,?_⟩
  intro a ac
  obtain ⟨i,iw,ai⟩ := g.1.2.2 a ac
  exact ⟨i,iw,(read i a).mpr ⟨iw,.inl ⟨ac,ai⟩⟩⟩

def GhDigitRange (w C : M.Domain) : Prop :=
  M.TransitiveSet C ∧ ∀ x, Fn0_d w w x → M.MemberSubset x C

include Z in
theorem gh_digit_range (hw : M.IsOmega w) :
    ∃ C E, GhDigitRange (M := M) w C ∧ Od_d E ∧ Fn0_d w C E ∧
      ∀ a, M.mem a C → ∃ i, M.mem i w ∧ Rd_entry_d i a E := by
  let W := ZFC.models_zf_l (hod_zfc Z)
  let L := ZF.modelsKP W
  let e := ghHodIncl Z
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  obtain ⟨V,v⟩ := ZF.v_exists_l (kp_pair_l L) W (hu.isOrdinal L)
  obtain ⟨o,_,ou⟩ := hu.1.1
  obtain ⟨E,ef,surj⟩ := gh_enumerate_small W (ZF.v_ordinal_mem_l _ W v ou)
    (ZFC.v_omega_countable_l (hod_zfc Z) hu v)
  have eq : w = e.map u := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hu)
  rw [eq]
  have up := image_function_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full
    (fn0_function_l L ef)
  refine ⟨e.map V,e.map E,⟨?_,?_⟩,hod_od_l E.property,fn0_of_function_l K up,?_⟩
  · intro a av b ba
    obtain ⟨a',ha,rfl⟩ := (e.full V a).mp av
    obtain ⟨b',hb,rfl⟩ := (e.full a' b).mp ba
    exact (e.full V _).mpr ⟨b',v_transitive_l _ v _ ha _ hb,rfl⟩
  · intro x xf p px
    obtain ⟨i,iw,j,jw,pair⟩ := xf.1 p px
    obtain ⟨a,au,rfl⟩ := (e.full u i).mp iw
    obtain ⟨b,bu,rfl⟩ := (e.full u j).mp jw
    obtain ⟨q,pq⟩ := (kp_pair_l L).total a b
    exact (e.full V p).mpr ⟨q,ZF.v_kpair_mem_l W (hu.isLimitOrdinal L) v
      (ZF.v_ordinal_mem_l _ W v au) (ZF.v_ordinal_mem_l _ W v bu) pq,
      kpair_unique_l M Z.1 (image_kpair_l e.map e.full pq) pair⟩
  · intro a av
    obtain ⟨a',ha,rfl⟩ := (e.full V a).mp av
    obtain ⟨i,iu,ia⟩ := surj a' ha
    exact ⟨e.map i,(e.full u _).mpr ⟨i,iu,rfl⟩,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair L) Z.1 i a' E).mp ia⟩

#print axioms gh_enumerate_small
#print axioms gh_digit_range
end UltimateL.Intro.RankMarker
