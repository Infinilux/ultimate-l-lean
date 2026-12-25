import UltimateL_WoodinGHSlidingClose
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


include Z in
/-- The second power calculation needs an extra ordinal strictly below
the decoding height. It is not available at omega+2. -/
theorem gh_sliding_families
    (real : Baire_d J w R) (tu : M.TransitiveSet U) (ru : Rd_closed_d U)
    (xu : M.mem X U) (rank : Vr_d U α X)
    (wτ : M.mem w τ) (τξ : M.mem τ ξ) (ξα : M.mem ξ α)
    (pow : GhSlidingPower (M:=M) R U P)
    (bu : M.mem B U) (bp : M.MemberSubset B P) : M.mem B X := by
  obtain ⟨D,F,du,fu,cert⟩ := rank
  obtain ⟨oa,fn,_⟩ := cert X xu
  obtain ⟨V,vd,xv⟩ := fn.2.1 ξ ξα
  have vu := tu D du V vd
  have rv := (gh_rank_history_value Z tu ru xu du fu cert xv).2
  apply ((cert B bu).2.2.2).mpr
  refine ⟨ξ,ξα,V,vd,xv,fun Y yb => ?_⟩
  obtain ⟨yu,yr⟩ := (pow Y).mp (bp Y yb)
  exact gh_real_sets_above_omega_successor Z real tu ru vu rv yr yu wτ τξ

set_predicate GhSlidingPush / ghSlidingPush_m (P H i B) in M :=
  ⟪∃ Y ∈ P, Y ∈ B ∧ rd_entry0_sat_l(Y,i,H)⟫

theorem gh_sliding_push_delta {n} (P H i B : Term n) :
    (ghSlidingPush_m P H i B).IsDelta0 :=
  .existsMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..))

set_predicate GhSlidingPowerPull / ghSlidingPowerPull_m (H C Y) in M :=
  ⟪∃ i ∈ C, rd_entry0_sat_l(Y,i,H)⟫

theorem gh_sliding_power_pull_delta {n} (H C Y : Term n) :
    (ghSlidingPowerPull_m H C Y).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

include Z in
set_option maxHeartbeats 2300000 in
/-- Rudimentary pushforward of a bounding family. No collection or
replacement is assumed inside U. -/
theorem gh_sliding_power_image
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (zu : M.mem ζ U) (pu : M.mem P U) (hu : M.mem H U) (xu : M.mem X U)
    (family : ∀ B, M.mem B U → M.MemberSubset B P → M.mem B X)
    (onto : ∀ i, M.mem i ζ → ∃ Y, M.mem Y P ∧ Rd_entry_d Y i H)
    (single : ∀ Y i j, M.mem Y P → M.mem i ζ → M.mem j ζ →
      Rd_entry_d Y i H → Rd_entry_d Y j H → i=j) :
    ∃ D, M.mem D U ∧ GhSlidingPower (M:=M) ζ U D := by
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ ghSlidingPush_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ gh_sliding_push_delta .. }
  let ρ : Env M 2 := ⟨fun i => [P,H].get i,fun _ => P⟩
  obtain ⟨G,gu,read⟩ := gh_sliding_relation Z lim tr lev φ ρ zu xu
    (Fin.cases pu (Fin.cases hu (fun i => i.elim0)))
  have law i B : Rd_entry_d i B G ↔ M.mem i ζ ∧ M.mem B X ∧ GhSlidingPush P H i B := by
    rw [read]
    simp only [φ,schema_eval,ghSlidingPush_sat_l Z.1]
    rfl
  obtain ⟨D,du,rows⟩ := rud.exists_l K .fibers gu xu gu
  refine ⟨D,du,fun C => ⟨fun cd => ⟨tu D du C cd,?_⟩,?_⟩⟩
  · intro i ic
    obtain ⟨B,_,read'⟩ := (rows C).mp cd
    exact ((law i B).mp ((read' i).mp ic)).1
  rintro ⟨cu,sub⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghSlidingPowerPull_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_sliding_power_pull_delta .. }
  let σ : Env M 2 := ⟨fun i => [H,C].get i,fun _ => H⟩
  obtain ⟨B,bu,cut⟩ := plain_jensen_limit_separation Z lim tr lev pu ψ σ
    (Fin.cases hu (Fin.cases cu (fun i => i.elim0)))
  have pick Y : M.mem Y B ↔ M.mem Y P ∧ GhSlidingPowerPull H C Y := by
    rw [cut]
    simp only [ψ,schema_read,ghSlidingPowerPull_sat_l Z.1]
    rfl
  have bx := family B bu (fun Y yb => ((pick Y).mp yb).1)
  refine (rows C).mpr ⟨B,bx,fun i => ?_⟩
  rw [law]
  constructor
  · intro ic
    obtain ⟨Y,yp,yi⟩ := onto i (sub i ic)
    exact ⟨sub i ic,bx,Y,yp,(pick Y).mpr ⟨yp,i,ic,yi⟩,yi⟩
  rintro ⟨iz,_,Y,yp,yb,yi⟩
  obtain ⟨_,j,jc,yj⟩ := (pick Y).mp yb
  exact (single Y j i yp (sub j jc) iz yj yi) ▸ jc

include Z in
set_option maxHeartbeats 2250000 in
theorem gh_sliding_hard_power
    (real : Baire_d J w R) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X L)
    (wτ : M.mem w τ) (τξ : M.mem τ ξ) (ξα : M.mem ξ α) :
    ∃ D, M.mem D U ∧ GhSlidingPower (M:=M) ζ U D := by
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,_,V,ν,W,rw,ez,cut⟩,zb,_⟩ := hard
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have rank := frame
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,vx,_⟩ := rank
  have oa := vx.ordinal_l xu
  have high : ¬ M.SuccessorOf α w := by
    intro eq
    have wa := oa.transitive ξ ξα τ τξ
    rcases (eq τ).mp wa with tw|same
    · exact KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive τ tw w wτ)
    obtain rfl := Z.1.eq_of_same_members τ w same
    exact KP.mem_irrefl_d K τ wτ
  obtain ⟨P,pu,pow⟩ := gh_sliding_power Z real seed lev su ready xr frame high
  have zn := (rw.2.2.1.bound_l ez).2
  obtain ⟨H,hu,rank⟩ := gh_sliding_ranks Z real seed lev su ready pu pow rw zn cut zb
  apply gh_sliding_power_image Z lim tr lev ((ht ζ).mp zb).1 pu hu xu
    (fun _ => gh_sliding_families Z real tu rud xu vx wτ τξ ξα pow)
  · intro i iz
    obtain ⟨Y,yv,yi⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zn i iz)
    have yp := (pow Y).mpr ⟨(cut Y i yi).mpr iz,(rw.1 Y).mp yv⟩
    exact ⟨Y,yp,(rank i iz Y yp).mpr yi⟩
  intro Y i j yp iz jz yi yj
  exact (fn0_function_l K rw.2.2.1).1.2 Y i j
    ((rank i iz Y yp).mp yi) ((rank j jz Y yp).mp yj)

#print axioms gh_sliding_hard_power
end UltimateL.Intro.RankMarker
