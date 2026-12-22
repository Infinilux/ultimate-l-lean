import UltimateL_WoodinGHThetaRegular
import UltimateL_WoodinGHKunenWords
import UltimateL_WoodinGHSmallAlphabet
import UltimateL_WoodinJensenReflection

/-! A pool of finite-word measures defined from ordinal parameters.
The table witnessing a representation need not be OD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse
variable {ω R A S θ P I C F Y q V : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)
    (index : Fseq_space_d J ω ω I)
    (minimum : ∀ T, Fseq_space_d J ω ω T → GhDegreeMinimum Z R T)

set_predicate GhPoolMeasure / ghPoolMeasure_m (w P U) in M :=
  ⟪∃ n ∈ w, ∃ X, Rq_words_d(n,P,X) ∧ FilterZF.maximal_sat_d(X,U) ∧ FilterZF.Cc_d(w,X,U)⟫

set_predicate GhPoolRow / ghPoolRow_m (R Y q I U) in M using Z, Z.1, J :=
  ⟪∃ B ∈ Y, ∃ r ∈ R, ∃ F C, GhValue(q,B,r,F) ∧ Fn0_d(I,C,F) ∧
    ∃ s ∈ I, rd_entry0_sat_l(s,U,F)⟫

set_predicate GhRowPool / ghRowPool_m (w R P Y q I V D) in M using Z, Z.1, J :=
  ⟪∀ U, U ∈ D ↔ U ∈ V ∧ GhPoolMeasure(w,P,U) ∧ GhPoolRow(R,Y,q,I,U)⟫

include Z in
theorem gh_row_pool {D} (hw : M.IsOmega ω) (ro : Od_d R) (op : M.IsOrdinal P) (yo : Od_d Y)
    (oq : M.IsOrdinal q) (io : Od_d I) (vo : Od_d V)
    (pool : GhRowPool Z ω R P Y q I V D) : Od_d D := by
  let φ : UnarySchema 7 := ⟨closedₛ ghRowPool_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,R,P,Y,q,I,V].get i,fun _ => R⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases ro (Fin.cases (od_ordinal_l Z op) (Fin.cases yo (Fin.cases (od_ordinal_l Z oq)
      (Fin.cases io (Fin.cases vo (fun i => i.elim0))))))))
  intro T
  have read : φ.denote ρ T ↔ GhRowPool Z ω R P Y q I V T := by
    simp only [φ,schema_eval,ghRowPool_sat_l Z]
    rfl
  exact read.trans ⟨fun law => Z.1.eq_of_same_members T D
    (fun U => (law U).trans (pool U).symm),fun e => e.symm ▸ pool⟩

include Z in
theorem gh_pool_read_unique {B r s U U' : M.Domain}
    (a : ∃ F C, GhValue Z q B r F ∧ Fn0_d I C F ∧ Rd_entry_d s U F)
    (b : ∃ F C, GhValue Z q B r F ∧ Fn0_d I C F ∧ Rd_entry_d s U' F) : U = U' := by
  obtain ⟨_,_,v,fn,su⟩ := a
  obtain ⟨_,_,v',_,su'⟩ := b
  obtain rfl := gh_read_value_unique Z v v'
  exact (fn0_function_l K fn).1.2 _ _ _ su su'

#print axioms gh_row_pool
#print axioms gh_pool_read_unique
end UltimateL.Intro.RankMarker
