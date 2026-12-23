import UltimateL_WoodinGHRealParameter

/-! The profile at a coordinate records membership for every real
parameter and every base of the chosen degree. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhProfile / ghProfile_m (q l B r i) in M using Z, Z.1, J :=
  ⟪∃ F X, GhValue(q,B,r,F) ∧ rd_entry0_sat_l(l,X,F) ∧ i ∈ X⟫

set_predicate GhProfileAgree / ghProfileAgree_m (q l Y R i j) in M using Z, Z.1, J :=
  ⟪∀ B ∈ Y, ∀ r ∈ R, GhProfile(q,l,B,r,i) ↔ GhProfile(q,l,B,r,j)⟫

set_predicate GhProfilePoint / ghProfilePoint_m (q l p) in M using Z, Z.1, J :=
  ⟪∃ i t B r, kpair0_sat_l(p,i,t) ∧ kpair0_sat_l(t,B,r) ∧ GhProfile(q,l,B,r,i)⟫

variable {κ Y R q l : M.Domain}

include Z in
theorem gh_profile_rows (ok : M.IsOrdinal κ) (oy : Od_d Y) (ro : Od_d R)
    (oq : M.IsOrdinal q) (ol : M.IsOrdinal l) :
    ∃ P, Od_d P ∧ ∀ i j, M.mem i κ → M.mem j κ →
      (GhSameRow (M := M) Y R P i j ↔ GhProfileAgree Z q l Y R i j) := by
  obtainₛ D,d := ⟪Y × R⟫ using J
  obtainₛ T,t := ⟪κ × D⟫ using J
  have do' := ob_product_l Z κ (ob_of_od_l Z κ oy) (ob_of_od_l Z κ ro) d
  have ht := ob_product_l Z κ (ob_parameter_l Z κ) do' t
  let φ : UnarySchema 2 := ⟨closedₛ ghProfilePoint_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [q,l].get i,fun _ => q⟩
  obtain ⟨P,op,read⟩ := oa_separation_l Z false κ φ ρ
    (Fin.cases (oa_ordinal_l Z false κ oq) (Fin.cases (oa_ordinal_l Z false κ ol)
      (fun i => i.elim0))) (oa_bracket_l.mpr ht)
  have spec p : M.mem p P ↔ M.mem p T ∧ GhProfilePoint Z q l p := by
    refine (read p).trans (and_congr Iff.rfl ?_)
    simp only [schema_eval,φ,ghProfilePoint_sat_l Z]
    rfl
  have eval i B r (ik : M.mem i κ) (by' : M.mem B Y) (rr : M.mem r R) :
      GhAtPair (M := M) P i B r ↔ GhProfile Z q l B r i := by
    constructor
    · rintro ⟨u,br,p,iu,pp⟩
      obtain ⟨_,_,_,_,_,iu',br',v⟩ := (spec p).mp pp
      obtain ⟨rfl,rfl⟩ := J.injective iu iu'
      obtain ⟨rfl,rfl⟩ := J.injective br br'
      exact v
    · intro v
      obtain ⟨u,br⟩ := J.total B r
      obtain ⟨p,iu⟩ := J.total i u
      have ud := (d u).mpr ⟨B,by',r,rr,br⟩
      exact ⟨u,br,p,iu,(spec p).mpr ⟨(t p).mpr ⟨i,ik,u,ud,iu⟩,i,u,B,r,iu,br,v⟩⟩
  refine ⟨P,(ob_ordinal_parameter_l Z ok).mp (oa_bracket_l.mp op),fun i j ik jk => ?_⟩
  exact ⟨fun h B y r a => (eval i B r ik y a).symm.trans ((h B y r a).trans (eval j B r jk y a)),
    fun h B y r a => (eval i B r ik y a).trans ((h B y r a).trans (eval j B r jk y a).symm)⟩

#print axioms gh_profile_rows
end UltimateL.Intro.RankMarker
