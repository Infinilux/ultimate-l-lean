import UltimateL_WoodinGHSlidingOrder
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


set_predicate GhSlidingSubset / ghSlidingSubset_m (R Y) in M :=
  ⟪Y ⊆ R⟫

def GhSlidingPower (R U P : M.Domain) : Prop :=
  ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R

include Z in
set_option maxHeartbeats 1150000 in
theorem gh_sliding_power
    (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (xr : M.mem x R) (frame : GhCutFrame Z U w q x α X E) (high : ¬ M.SuccessorOf α w) :
    ∃ P, M.mem P U ∧ GhSlidingPower (M:=M) R U P := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
  have wa := gh_real_rank_above_omega Z real tu rud xu rank xr xx
  have oa := rank.ordinal_l xu
  have above : ∃ τ, M.mem w τ ∧ M.mem τ α := by
    apply Classical.byContradiction
    intro no
    apply high
    intro i
    constructor
    · intro ia
      rcases KP.ordinal_trichotomy_l K (oa.mem ia) (real.1.isOrdinal K) with eq|iw|wi
      · exact .inr (eq ▸ fun _ => Iff.rfl)
      · exact .inl iw
      exact (no ⟨i,wi,ia⟩).elim
    rintro (iw|eq)
    · exact oa.transitive w wa i iw
    obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact wa
  obtain ⟨τ,wt,ta⟩ := above
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru := tu S su R rs
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ ghSlidingSubset_m (.bound 1) .newest
    delta0 := deltaₛ .atom _ _ _ }
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  obtain ⟨P,pu,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev xu φ ρ (fun _ => ru)
  have pick Y : M.mem Y P ↔ M.mem Y X ∧ M.MemberSubset Y R := by
    rw [read]
    simp only [φ,schema_read,ghSlidingSubset_sat_l]
    rfl
  refine ⟨P,pu,fun Y => (pick Y).trans ⟨fun h => ⟨tu X xu Y h.1,h.2⟩,fun h => ?_⟩⟩
  exact ⟨gh_real_sets_above_omega_successor Z real tu rud xu rank h.2 h.1 wt ta,h.2⟩

include Z in
set_option maxHeartbeats 1800000 in
/-- An actual bounded table on the *whole* real part of U. The ambient
ranking W is used only to verify equality of entries, not as a parameter
to any of the small separations. -/
theorem gh_sliding_ranks
    (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (pu : M.mem P U) (power : GhSlidingPower (M:=M) R U P)
    (rw : RankedWadge (D:=M) w R V ν W)
    (zn : M.mem ζ ν) (cut : ∀ Y ρ, Rd_entry_d Y ρ W → (M.mem Y U ↔ M.mem ρ ζ))
    (zb : M.mem ζ β) :
    ∃ H, M.mem H U ∧ GhPrefixReads (M:=M) P W H ζ := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have rt := tu S su R rs
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  obtain ⟨v,basis,carried⟩ := gh_basis_of_native Z real tu su rs wt ready.2.2
  obtain ⟨C,cu,table⟩ := gh_sliding_order Z basis lim tr lev rt carried pu
  have eq : v.w = w := basis.reals.1.eq_l Z.1 real.1
  rw [eq] at table
  have sub Y (yp : M.mem Y P) := (rw.1 Y).mpr ((power Y).mp yp).2
  have unique := (fn0_function_l K rw.2.2.1).1.2
  obtainₛ (point) F,ff,read := ⟪Y ∈ P ↦ j ∈ ζ | rd_entry0_sat_l(Y,j,W)⟫ using J
  case value =>
    intro Y yp
    obtain ⟨j,_,yj⟩ := rw.2.2.1.2.1 Y (sub Y yp)
    exact ⟨j,(cut Y j yj).mp ((power Y).mp yp).1,yj,fun i => unique Y j i yj⟩
  have onto : M.IsSetSurjectiveOnto J F P ζ := by
    intro i iz
    obtain ⟨Y,yv,yi⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zn i iz)
    have yp := (power Y).mpr ⟨(cut Y i yi).mpr iz,(rw.1 Y).mp yv⟩
    exact ⟨Y,yp,(read Y i).mpr ⟨yp,yi⟩⟩
  have cmp Y B (yp : M.mem Y P) (bp : M.mem B P) :
      Rd_entry_d Y B C ↔ GhRankLt (M:=M) ζ F Y B := by
    obtain ⟨i,iz,yi⟩ := ff.2.2 Y yp
    obtain ⟨j,jz,bj⟩ := ff.2.2 B bp
    refine (table Y B yp bp).trans ((rw.2.2.2.2 Y (sub Y yp) B (sub B bp) i
      (rw.2.1.transitive ζ zn i iz) j (rw.2.1.transitive ζ zn j jz)
      ((read Y i).mp yi).2 ((read B j).mp bj).2).trans ?_)
    refine ⟨fun h => ⟨i,iz,yi,j,jz,bj,h⟩,?_⟩
    rintro ⟨s,_,ys,t,_,bt,st⟩
    exact ff.1.2 Y s i ys yi ▸ ff.1.2 B t j bt bj ▸ st
  obtain ⟨H,hu,h⟩ := gh_sliding_prefix_inside Z (rw.2.1.mem zn) ff onto cmp tr lim lev ht cross
    pu cu zb (fun _ i => i)
  exact ⟨H,hu,fun i iz Y yp => (h i iz Y yp).trans ((read Y i).trans (and_iff_right yp))⟩

#print axioms gh_sliding_power
#print axioms gh_sliding_ranks
end UltimateL.Intro.RankMarker
