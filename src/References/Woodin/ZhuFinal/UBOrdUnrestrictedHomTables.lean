import UBOrdClockThread
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {n : Nat} (φ : BinarySchema n)
include Z in
theorem gh_unrestricted_table {A : M.Domain} (ρ : Env M n)
    (R : M.Domain → M.Domain → Prop) (sat : ∀ x y, φ.denote ρ x y ↔ R x y)
    (total : ∀ x, M.mem x A → ∃ y, R x y)
    (unique : ∀ x, M.mem x A → ∀ y z, R x y → R x z → y = z) :
    ∃ B F, Fn0_d A B F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x A ∧ R x y := by
  have all x (xa : M.mem x A) : ∃ y, φ.denote ρ x y := by
    obtain ⟨y,h⟩ := total x xa
    exact ⟨y,(sat x y).mpr h⟩
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ A all
  have same x xa y z (h : φ.denote ρ x y) (k : φ.denote ρ x z) :=
    unique x xa y z ((sat x y).mp h) ((sat x z).mp k)
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ all same (target := B) (by
    intro x y xa h
    obtain ⟨z,hz,k⟩ := collect x xa
    exact (same x xa y z h k).symm ▸ hz)
  refine ⟨B,F,fn0_of_function_l K ff,fun x y => (read x y).trans (and_congr_right fun _ => sat x y)⟩
end
variable {ω P Q T κ F p I₀ C : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
  (index : Fseq_space_d I ω ω I₀) (tab : Fn0_d I₀ C F)
  (alpha : GhAlphabet Z ω P κ F p)
include hw ok index in
theorem gh_unrestricted_sources :
    ∃ B L, Fn0_d I₀ B L ∧
      ∀ s X, Rd_entry_d s X L ↔ M.mem s I₀ ∧ GhSourceOf (M := M) ω P Q T κ s X := by
  -- Keep the existing public parameter for compatibility.
  have _ := ok
  let φ : BinarySchema 5 := ⟨closedₛ ghSourceOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,T,κ].get i,fun _ => ω⟩
  have sat s X : φ.denote ρ s X ↔ GhSourceOf ω P Q T κ s X := by
    simp only [φ,schema_read,ghSourceOf_sat_l Z.1]
    rfl
  refine gh_unrestricted_table Z φ ρ _ sat ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s ((hw.isOrdinal K).transitive n nw)
    exact ⟨X,n,nw,fn0_of_function_l K sf,A,R,h⟩
  · rintro s _ X Y ⟨n,_,sf,A,R,h⟩ ⟨m,_,sm,B,S,k⟩
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
    exact (gh_stage_unique Z h k).2.2

include hw wk ok index tab alpha in
theorem gh_unrestricted_maps :
    ∃ B D, Fn0_d I₀ B D ∧
      ∀ s f, Rd_entry_d s f D ↔ M.mem s I₀ ∧ GhMapOf (M := M) ω P Q T κ F p s f := by
  -- Keep the existing public parameter for compatibility.
  have _ := ok
  let φ : BinarySchema 7 := ⟨closedₛ ghMapOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,P,Q,T,κ,F,p].get i,fun _ => ω⟩
  have sat s f : φ.denote ρ s f ↔ GhMapOf ω P Q T κ F p s f := by
    simp only [φ,schema_read,ghMapOf_sat_l Z]
    rfl
  refine gh_unrestricted_table Z φ ρ _ sat ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have ow := hw.isOrdinal K
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s (ow.transitive n nw)
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z I n p
    obtain ⟨f,_,enc⟩ := gh_encoder Z wk index tab alpha (fn0_of_function_l K sf)
      (ow.transitive n nw) (ow.mem nw) h.2.2 ((rq_words_l Z).mpr ys)
    exact ⟨f,n,nw,fn0_of_function_l K sf,A,R,X,h,enc⟩
  · rintro s _ f g m ⟨_,_,sf,_,_,_,h,enc⟩
    exact gh_stage_map Z h sf m enc


#print axioms gh_unrestricted_table
#print axioms gh_unrestricted_sources
#print axioms gh_unrestricted_maps
end UltimateL.HODSeat.UBScaleSource
