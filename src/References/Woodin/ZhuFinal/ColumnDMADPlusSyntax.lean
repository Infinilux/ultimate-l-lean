import ColumnDMLocalReadSyntax
import ColumnDMOrdinalDetSyntax
import UBDerivedRelativeRecovery
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3000000
set_predicate_rule dmLocalRead := dmLocalRead_sat_l

set_predicate DMInfinity / dmInfinity_m (R) in M using Z,Z.1,K,I :=
  ⟪∀B,B⊆R→∃τ c,KP.ord0_sat_l(τ)∧c⊆τ∧
    ((∀x∈R,x∈B↔dmLocalRead_sat_l[true] (c,x))∨(∀x∈R,x∈B↔dmLocalRead_sat_l[false] (c,x)))⟫

theorem dm_reader_seed_unique (b:Bool) {C x:M.Domain}:
    (∃U,∃s:Seed (M:=M) C x U,if b then LocalRootRead Z s else LocalRankRead Z s)↔
    ∀U (s:Seed (M:=M) C x U),if b then LocalRootRead Z s else LocalRankRead Z s:=by
  constructor
  · rintro ⟨U,s,rd⟩ U' s'
    have eq:=vp_seed_unique Z s s'
    subst U'
    exact rd
  · intro h
    obtain ⟨U,s⟩:=seed_exists Z C x
    exact ⟨U,s,h U s⟩

theorem dm_infinity_read {R:M.Domain}:DMInfinity Z R↔LocalInfinityClause Z R:=by
  constructor
  · intro h B sub
    obtain ⟨τ,c,ord,csub,L|L⟩:=h B sub
    · refine ⟨τ,c,ord,csub,.inl ?_⟩
      intro x xr U s
      exact (L x xr).trans ⟨fun h=> (dm_reader_seed_unique Z true).mp h U s,
        fun h=>⟨U,s,h⟩⟩
    · refine ⟨τ,c,ord,csub,.inr ?_⟩
      intro x xr U s
      exact (L x xr).trans ⟨fun h=> (dm_reader_seed_unique Z false).mp h U s,
        fun h=>⟨U,s,h⟩⟩
  · intro h B sub
    obtain ⟨τ,c,ord,csub,L|L⟩:=h B sub
    · refine ⟨τ,c,ord,csub,.inl ?_⟩
      intro x xr
      obtain ⟨U,s⟩:=seed_exists Z c x
      exact (L x xr U s).trans ⟨fun h=>⟨U,s,h⟩,fun h=>(dm_reader_seed_unique Z true).mp h U s⟩
    · refine ⟨τ,c,ord,csub,.inr ?_⟩
      intro x xr
      obtain ⟨U,s⟩:=seed_exists Z c x
      exact (L x xr U s).trans ⟨fun h=>⟨U,s,h⟩,fun h=>(dm_reader_seed_unique Z false).mp h U s⟩

/-- Exact native sentence in the model's own real set; this is the
same AD+ package already verified for the original trace. -/
set_predicate DMADPlus / dmADPlus_m (R) in M using Z,Z.1,K,I :=
  ⟪∃w θ T,baire_sat_l(w,R)∧Theta(R,θ)∧fseq_space_sat_l(w,w,T)∧
    (∀A,A⊆R→det_sat_l(w,R,T,A))∧dc_sat_l(w)∧DMInfinity(R)∧∀γ∈θ,DMOrdinalDet(w,γ,R)⟫

theorem dm_adplus_read {R:M.Domain}:DMADPlus Z R↔PrincipalADPlus Z R:=by
  constructor
  · rintro ⟨w,θ,T,real,th,fs,ad,dc,inf,det⟩
    exact ⟨w,θ,real,th,(ad_iff_l I Z.1 real fs).mpr ad,dc,(dm_infinity_read Z).mp inf,fun γ h=>(dm_ordinal_det_read Z).mp (det γ h)⟩
  · rintro ⟨w,θ,real,th,ad,dc,inf,det⟩
    obtain ⟨T,fs⟩:=ZF.fseq_space_exists_l I Z real.1 w
    exact ⟨w,θ,T,real,th,fs,(ad_iff_l I Z.1 real fs).mp ad,dc,(dm_infinity_read Z).mpr inf,fun γ h=>(dm_ordinal_det_read Z).mpr (det γ h)⟩

#print axioms dm_infinity_read
#print axioms dm_adplus_read
end UltimateL.RouteDM
