import UltimateL_WoodinGHWoodinTupleStrata

/-! A single actual HOD(p) set of positive, genuinely realised
finite-arity conditions. Rank bounding and simultaneous chart collection
are internal; the sequence of all model-naturals is not replaced by
a metatheoretic family indexed by Nat. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate GhWoodinTupleLabels / ghWoodinTupleLabels_m (w S p n B) in M using Z, K, Z.1, J :=
  ⟪∃ A O z L C, GhWoodinTupleStratum(w,n,A) ∧ GhWideFibre(w,S,p,A,B,O,z,L,C)⟫
set_predicate GhWoodinTuplePositive / ghWoodinTuplePositive_m (w S p n q) in M using Z, K, Z.1, J :=
  ⟪∃ A B O z L C, GhWoodinTupleStratum(w,n,A) ∧ GhWideFibre(w,S,p,A,B,O,z,L,C) ∧ q∈B ∧ q≠z⟫
set_predicate GhWoodinTupleCarrier / ghWoodinTupleCarrier_m (w S p P) in M using Z, K, Z.1, J :=
  ⟪∀ a, a∈P ↔ ∃ n∈w, ∃ q, kpair0_sat_l(a,n,q) ∧ GhWoodinTuplePositive(w,S,p,n,q)⟫

theorem gh_woodin_tuple_labels_unique {w S p n B T : M.Domain} (a : GhWoodinTupleLabels Z w S p n B)
    (b : GhWoodinTupleLabels Z w S p n T) : B=T := by
  obtain ⟨A,O,z,L,C,sa,fib⟩ := a
  obtain ⟨A',O',z',L',C',sb,fi⟩ := b
  obtain rfl : A'=A := Z.1.eq_of_same_members _ _ fun x => (sb x).trans (sa x).symm
  exact (gh_wide_fibre_unique Z fib fi).1

theorem gh_woodin_tuple_carrier {w R S : M.Domain} (real : Baire_d J w R)
    (words : Fseq_space_d J w w S) (p : M.Domain) :
    ∃ P, Hb_d p P ∧ GhWoodinTupleCarrier Z w S p P := by
  have total (n : M.Domain) (nw : M.mem n w) : ∃ B, GhWoodinTupleLabels Z w S p n B := by
    obtain ⟨A,B,O,z,L,C,st,fib,_⟩ := gh_woodin_tuple_fibre Z real words p nw
    exact ⟨B.val,A,O.val,z.val,L.val,C.val,st,fib⟩
  have unique (n : M.Domain) (_ : M.mem n w) B T
      (a : GhWoodinTupleLabels Z w S p n B) (b : GhWoodinTupleLabels Z w S p n T) :
      B=T := gh_woodin_tuple_labels_unique Z a b
  obtainₛ (via [unique]) Y,rng := ⟪n ∈ w ↦ B | GhWoodinTupleLabels(w,S,p,n,B)⟫ using J
  obtainₛ V,un := ⟪⋃Y⟫
  obtainₛ D,prd := ⟪w × V⟫ using J
  obtainₛ P,sub := ⟪a ∈ D | ∃ n∈w, ∃ q, kpair0_sat_l(a,n,q) ∧ GhWoodinTuplePositive(w,S,p,n,q)⟫ using J
  have law : GhWoodinTupleCarrier Z w S p P := by
    intro a
    apply (sub a).trans
    apply and_iff_right_of_imp
    rintro ⟨n,nw,q,ap,A,B,O,z,L,C,st,fib,qb,_⟩
    exact (prd a).mpr ⟨n,nw,q,(un q).mpr ⟨B,(rng B).mpr ⟨n,nw,A,O,z,L,C,st,fib⟩,qb⟩,ap⟩
  have ow := ob_ordinal_l Z p (real.1.isOrdinal K)
  have os := oa_bracket_l.mp (ha_oa_l (gh_wide_fseq_hod Z real.1 words p))
  let φ : UnarySchema 3 := ⟨closedₛ ghWoodinTupleCarrier_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,S,p].get i,fun _ => p⟩
  have od : Ob_d p P := by
    apply ob_closed_l Z p φ ρ (Fin.cases ow (Fin.cases os (Fin.cases (ob_parameter_l Z p) (fun i => i.elim0))))
    intro a
    have read : φ.denote ρ a ↔ GhWoodinTupleCarrier Z w S p a := by
      simp only [φ,schema_eval,ghWoodinTupleCarrier_sat_l Z]
      rfl
    exact read.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun q => (h q).trans (law q).symm,
      fun eq => eq.symm ▸ law⟩
  refine ⟨P,ha_of_members_l Z (oa_bracket_l.mpr od) (fun r rr => ?_),law⟩
  obtain ⟨n,nw,q,pr,A,B,O,z,L,C,_,fib,qb,_⟩ := (law r).mp rr
  obtain ⟨Y',⟨c,idx,_⟩,_⟩ := (fib.1 q).mp qb
  have oq := idx.elim fun _ h => od_eval_ordinal_l J Z h.1
  exact ha_kpair_l Z (ha_ordinal_l Z false p ((real.1.isOrdinal K).mem nw)) (ha_ordinal_l Z false p oq) pr

#print axioms gh_woodin_tuple_labels_unique
#print axioms gh_woodin_tuple_carrier
end UltimateL.Intro.RankMarker
