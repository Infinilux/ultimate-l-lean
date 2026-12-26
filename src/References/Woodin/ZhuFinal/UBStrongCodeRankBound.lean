import UBStrongCodeRanks
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

set_predicate VpRankUpper / vpRankUpper_m (U G F Q w π H σ d γ) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(γ) ∧
    ∀ p b,VpConfigRank(U,G,F,Q,w,π,H,σ,d,p,b) → b ∈ γ⟫

theorem vp_rank_bound_at {w D B U G F Q π H σ d : M.Domain}
    (ff : M.IsSetFunctionFromTo J F D B) (dd : M.mem d D) :
    ∃ γ,VpRankUpper U G F Q w π H σ d γ := by
  obtain ⟨a,_,da⟩ := ff.2.2 d dd
  obtain ⟨T,E,tl,el⟩ := vp_local_spaces_at Z (U:=U) (G:=G) (d:=d) (a:=a) (Q:=Q) (H:=H) (σ:=σ)
  obtain ⟨Y,γ,r,cert,killed,read⟩ := vp_dead_min_table Z T a E
  refine ⟨γ,cert.2.1,fun p b h=>?_⟩
  obtain ⟨a',T',E',u',da',tl',el',chart',r'⟩ := h
  have eq := ff.1.2 d a' a da' da
  subst a'
  have eq := vp_local_space_unique Z tl' tl
  subst T'
  have eq := vp_local_edges_unique Z el' el
  subst E'
  exact (cert.2.2.1.bound_l ((read u' b).mpr r')).2

/-- Collect one ordinal bound per factor, then use only actual
ZF Collection and ordinal bounding to get a uniform set-sized bound.
No choice of local tables is required. -/
theorem vp_uniform_rank_bound {w D B U G F Q π H σ z : M.Domain}
    (ff : M.IsSetFunctionFromTo J F D B) (oz : M.IsOrdinal z) :
    ∃ γ,M.IsOrdinal γ ∧ M.mem z γ ∧ ∀ d p b,M.mem d D →
      VpConfigRank U G F Q w π H σ d p b → M.mem b γ := by
  let φ : BinarySchema 8 := ⟨closedₛ vpRankUpper_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest⟩
  let ρ : Env M 8 := ⟨fun i=>[U,G,F,Q,w,π,H,σ].get i,fun _=>U⟩
  have read d γ : φ.denote ρ d γ ↔ VpRankUpper U G F Q w π H σ d γ := by
    simp only [φ,schema_eval,vpRankUpper_sat_l Z.1]; rfl
  obtain ⟨W,cover⟩ := ZF.collection_exists_d Z φ ρ D
    (fun d dd=>(vp_rank_bound_at Z ff dd).imp fun γ h=>(read d γ).mpr h)
  obtain ⟨V,vl⟩ := KP.exists_insert K W z
  obtain ⟨P,pl⟩ := KP.exists_pair K V V
  obtain ⟨η,oη,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) P
  have inside g (gv : M.mem g V) (og : M.IsOrdinal g) : M.mem g η :=
    bound V ((pl V).mpr (.inl rfl)) g gv og
  refine ⟨η,oη,inside z ((vl z).mpr (.inr rfl)) oz,fun d p b dd h=>?_⟩
  obtain ⟨γ,γW,γbound⟩ := cover d dd
  have hb := (read d γ).mp γbound
  exact oη.transitive γ (inside γ ((vl γ).mpr (.inl γW)) hb.1) b (hb.2 p b h)

#print axioms vp_uniform_rank_bound
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
