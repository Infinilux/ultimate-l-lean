import ColumnFactorFiniteSeedRelative
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z in
/-- Local object in L(S,x) has an actual bounded La0 certificate
from the explicit finite seed; the witness also belongs to L(S,x). -/
theorem finite_seed_local_la0 {S x α T U A : M.Domain}
    (seed : Seed (M:=M) S x U) (oa : M.IsOrdinal α)
    (spec : FactorFiniteSeed (M:=M) S x α T) (tr : M.TransitiveSet T)
    (alive : La_d U A) :
    ∃ C,La_d U C ∧ La0_d T C A := by
  have ts := finite_seed_in_relative Z seed oa spec
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let T₀ : N.Domain := ⟨T,ts⟩
  let A₀ : N.Domain := ⟨A,alive⟩
  let s : N.Domain := ⟨S,seed.contains_left Z⟩
  let x' : N.Domain := ⟨x,seed.contains_right Z⟩
  let U₀ : N.Domain := ⟨U,la_seed_l U (ZF.models_kpi_l Z)⟩
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨U',su⟩ := seed_exists W s x'
  have eq : U'=U₀ := Subtype.ext ((su.image Z W (la_inner_l Z seed.transitive)).unique Z seed)
  subst U'
  have str : N.TransitiveSet T₀ := fun a at' b ba=>tr a.val at' b.val ba
  have sr : N.mem s T₀ := (finite_seed_read Z spec S).mpr (.inr (.inr (.inr (.inl rfl))))
  have xr : N.mem x' T₀ := (finite_seed_read Z spec x).mpr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have all := la_model_all_l Z seed.transitive A₀
  have h : La_d T₀ A₀ := seed_mono_both W su
    (la_transitive_l T₀ (ZF.models_kpi_l W) str (la_seed_l T₀ (ZF.models_kpi_l W)) sr)
    (la_transitive_l T₀ (ZF.models_kpi_l W) str (la_seed_l T₀ (ZF.models_kpi_l W)) xr) str all
  obtain ⟨c,hc⟩ := (la_witness_l T₀ W.1 A₀).mp h
  let ρ : Env N 3 := ⟨fun i=>[T₀,c,A₀].get i,fun _=>T₀⟩
  have h₀ := (la0_sat_l (ZF.modelsKP W) ρ (.bound 0) (.bound 1) (.bound 2)).mpr hc
  have h₁ := (delta0_image_l e.map e.inj e.full (la0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mp h₀
  exact ⟨c.val,c.property,(la0_sat_l K (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mp h₁⟩

#print axioms finite_seed_local_la0
end UltimateL.RouteCol
