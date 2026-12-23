import UltimateL_WoodinGHDenseEval

/-! A single universal continuous evaluation relation in the smaller KP structure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)

set_predicate GhDenseRun / ghDenseRun_m (ω R f g d q y) in M :=
  ⟪∃ c ∈ R, ∃ x ∈ R, kpair0_sat_l(q,c,x) ∧ GhDenseEval(ω,R,f,g,d,c,x,y)⟫

theorem ghDenseRun_delta {n} (w R f g d q y : Term n) :
    (ghDenseRun_m w R f g d q y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ghDenseEval_delta ..)))

include k Z in
theorem gh_image_product (R : L.Domain) :
    ∃ Q : L.Domain, M.IsCartesianProduct J (e.map Q) (e.map R) (e.map R) := by
  obtain ⟨Q,prod⟩ := KP.kprod_exists_l k R R
  exact ⟨Q,image_product_l (hEM:=k.1) (hPM:=KP.exists_pair k)
    (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod⟩

include k Z in
theorem gh_image_responses {w R : L.Domain} (real : Baire_d J (e.map w) (e.map R)) :
    ∃ P : L.Domain, GhResponses (M := M) (e.map w) (e.map R) (e.map P) := by
  obtain ⟨l,r,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨d₀,dr,codes⟩ := gh_dense_codes Z real idx
  obtain ⟨f,_,rfl⟩ := (e.full R l).mp ((real.2 _).mpr (fn0_function_l K idx.fst))
  obtain ⟨g,_,rfl⟩ := (e.full R r).mp ((real.2 _).mpr (fn0_function_l K idx.snd))
  obtain ⟨d,_,rfl⟩ := (e.full R d₀).mp dr
  obtain ⟨Q,prod⟩ := gh_image_product Z k e R
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghDenseRun_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghDenseRun_delta .. }
  let ρ : Env L 5 := ⟨fun i => [w,R,f,g,d].get i,fun _ => w⟩
  obtain ⟨P,h⟩ := gh_image_relation Z k e φ ρ Q R
  have read q y : Rd_entry_d q y (e.map P) ↔ M.mem q (e.map Q) ∧ M.mem y (e.map R) ∧
      GhDenseRun (e.map w) (e.map R) (e.map f) (e.map g) (e.map d) q y := by
    rw [h]
    simp only [schema_eval,φ,ghDenseRun_sat_l Z.1]
    rfl
  refine ⟨P,fun F mf => ?_⟩
  obtain ⟨c,cr,code⟩ := codes F mf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨q,cx,qy⟩
    obtain ⟨_,_,_,_,_,_,p,v⟩ := (read q y).mp qy
    obtain ⟨rfl,rfl⟩ := J.injective cx p
    exact (code x y xr yr).mp v
  · intro xy
    obtain ⟨q,cx⟩ := J.total c x
    exact ⟨q,cx,(read q y).mpr ⟨(prod q).mpr ⟨c,cr,x,xr,cx⟩,
      yr,c,cr,x,xr,cx,(code x y xr yr).mpr xy⟩⟩

#print axioms ghDenseRun_delta
#print axioms gh_image_product
#print axioms gh_image_responses
end UltimateL.Intro.RankMarker
