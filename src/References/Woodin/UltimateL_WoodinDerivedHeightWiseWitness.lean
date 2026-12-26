import UltimateL_WoodinDerivedHCPointWitness

/-! # Choosing the set-witness comparison only up to the requested height

In Steel's Lemma 6.6(b) one chooses the generic *after* specifying the
ordinal. A single fully wellfounded comparison with cofinal ordinal
images is not part of the lemma. Here the middle structure and both legs
may vary even with the point. We require agreement only on the four
saved parameters and the point, never on the set witness.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z

structure RelativePointComparison {W : Structure.{z}} {E : Structure.{v}}
    (S w R A x : W.Domain) (S' w' R' A' x' β : E.Domain) where
  mid : Structure.{u}
  model : mid.Models ZF
  j : W.Domain → mid.Domain
  e : FullMap mid E
  elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env mid n),
    (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ)
  ba : Baire_d (kp_pair_l (ZF.modelsKP model)) (j w) (j R)
  dc : Dc_d (kp_pair_l (ZF.modelsKP model)) (j w)
  seed : e.map (j S) = S'
  omega : e.map (j w) = w'
  reals : e.map (j R) = R'
  first : e.map (j A) = A'
  point : e.map (j x) = x'
  reaches : ∃ α, mid.IsOrdinal α ∧ E.MemberSubset β (e.map α)

/-- Separation of the source section with *upper* relative-set witnesses:
the tower is chosen for this point and this bound. In particular there
is no single tower with an externally wellfounded or cofinal height.
The existence of these local comparisons and section homogeneity are
separate, not asserted here. -/
theorem hc_relative_section_of_per_height_towers {W : Structure.{z}} {E : Structure.{v}}
    (ZW : W.Models ZF) (ZE : E.Models ZF)
    {S w R A : W.Domain} {S' w' R' A' : E.Domain} (points : W.Domain → E.Domain)
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) w' R')
    (aL : Relative.La_d S' A') (φ : HcTwoFormula 1)
    (select : ∀ x, W.mem x R → ∀ β, E.IsOrdinal β →
      Nonempty (RelativePointComparison.{u} S w R A x S' w' R' A' (points x) β)) :
    ∃ U : W.Domain, ∀ x, W.mem x U ↔ W.mem x R ∧
      ∃ B, Relative.La_d S' B ∧ E.MemberSubset B R' ∧
        φ.truth (Kh_counted_d w') A' B (fun _ => points x) := by
  obtain ⟨U,hU⟩ := hc_saved_section_exists ZW S w R A φ
  refine ⟨U,fun x => (hU x).trans (and_congr_right fun hx => ⟨?_,?_⟩)⟩
  · intro lower
    have someLevel := aL
    obtain ⟨β,D,idx,_⟩ := someLevel
    obtain ⟨t⟩ := select x hx β idx.1
    let ρ : Env W 5 := ⟨fun i => [x,A,R,w,S].get i,fun _ => A⟩
    let η : Env t.mid 5 := image_env_l t.j ρ
    have yes := (hcSavedAtPoint_truth ZW φ ρ).mpr lower
    obtain ⟨α,B,o,hB⟩ := (hcSavedAtPoint_truth t.model φ η).mp
      ((t.elem _ (hcSavedAtPoint_closed φ) ρ η (fun _ => rfl)).mpr yes)
    have ba' : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (t.e.map (t.j w)) (t.e.map (t.j R)) := by
      rw [t.omega,t.reals]; exact baE
    have moved := (hc_witness_at_image t.e t.model ZE t.ba ba' t.dc φ (fun _ => t.j x)).mp hB
    change HcWitnessAt (t.e.map (t.j S)) (t.e.map (t.j w)) (t.e.map (t.j R))
      (t.e.map (t.j A)) (t.e.map α) (t.e.map B) φ (fun _ => t.e.map (t.j x)) at moved
    rw [t.seed,t.omega,t.reals,t.first,t.point] at moved
    have ord := image_ordinal_l t.e.map t.e.inj t.e.full t.model.1
      (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE)) o
    exact ⟨t.e.map B,(hc_witness_some_level_iff ZE aL φ _).mp ⟨t.e.map α,ord,moved⟩⟩
  · rintro ⟨B,h⟩
    obtain ⟨β,ob,D,idx,inA,inB,sub,yes⟩ := (hc_witness_some_level_iff ZE aL φ _).mpr h
    obtain ⟨t⟩ := select x hx β ob
    obtain ⟨α,o,le⟩ := t.reaches
    obtain ⟨D',idx'⟩ := Relative.ja_value_exists_l S' (ZF.models_kpi_l ZE) (t.e.map α)
    have inc := Relative.ja_mono_l S' (ZF.models_kpi_l ZE) le idx idx'
    have witness : HcWitnessAt (t.e.map (t.j S)) (t.e.map (t.j w)) (t.e.map (t.j R))
        (t.e.map (t.j A)) (t.e.map α) B φ (fun _ => t.e.map (t.j x)) := by
      rw [t.seed,t.omega,t.reals,t.first,t.point]
      exact ⟨D',idx',inc _ inA,inc _ inB,sub,yes⟩
    have ba' : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (t.e.map (t.j w)) (t.e.map (t.j R)) := by
      rw [t.omega,t.reals]; exact baE
    exact hc_point_witness_of_aligned_tower ZW t.model ZE t.j t.e t.elem o t.ba ba' t.dc φ witness

#print axioms hc_relative_section_of_per_height_towers
end UltimateL.Intro.WeakCollapse
