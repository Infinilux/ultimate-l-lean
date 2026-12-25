import UltimateL_WoodinGHBoundedAttractPlate

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {l c η V : M.Domain}

include Z in
theorem gh_attract_single (oa : M.IsOrdinal a) (rows : GhAttractRows (M:=M) R W V G a)
    (xr : M.mem x R) (ja : M.mem j a) (ia : M.mem i a)
    (xj : Rd_entry_d x j G) (xi : Rd_entry_d x i G) : j=i := by
  rcases oa.compare_eq_l Z.1 ja ia with h|h|h
  · exact h
  · exact ((rows i ia x xr).mp xi).1 j h xj |>.elim
  · exact ((rows j ja x xr).mp xj).1 i h xi |>.elim

include Z in
set_option maxHeartbeats 1100000 in
/-- One actual first-entry table for all stages below ζ, in U, with a
single strict bound b < ζ. Neither totality nor well-foundedness of the
input is needed. -/
theorem gh_attract_bound
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (wu : M.mem W U) (vu : M.mem V U) :
    ∃ G b, M.mem G U ∧ M.mem b ζ ∧ GhAttractRows (M:=M) R W V G ζ ∧
      ∀ y i, M.mem y R → M.mem i ζ → Rd_entry_d y i G → M.mem i b := by
  have no := gh_sliding_hard_unbounded Z real idx xr hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  obtain ⟨G,gu,rows⟩ := gh_attract_prefix_inside Z tr lim lev ht cross (tu S su R rs) wu vu zb
  apply Classical.byContradiction
  intro miss
  apply no G gu
  refine ⟨fun _ _ _ yr iz jz => gh_attract_single Z lz.1 rows yr iz jz,?_⟩
  intro a az
  obtain ⟨b,bz,ab⟩ := lz.2.2 a az
  apply Classical.byContradiction
  intro low
  apply miss
  refine ⟨G,b,gu,bz,rows,fun y i yr iz yi => ?_⟩
  rcases lz.1.compare_eq_l Z.1 az iz with h|h|h
  · exact h ▸ ab
  · exact (low ⟨i,iz,h,y,yr,yi⟩).elim
  · exact (lz.1.mem bz).transitive _ ab _ h

set_predicate GhAttractHit / ghAttractHit_m (b G y) in M :=
  ⟪∃ i ∈ b, rd_entry0_sat_l(y,i,G)⟫

theorem gh_attract_hit_delta {n} (b G y : Term n) :
    (ghAttractHit_m b G y).IsDelta0 := .existsMem _ (rd_entry0_delta_l ..)

include Z in
theorem gh_attract_least (oa : M.IsOrdinal a) (rows : GhAttractRows (M:=M) R W V G a)
    (closed : ∀ u, M.mem u R →
      (∀ y, M.mem y R → Rd_entry_d y u W →
        ∃ z, M.mem z R ∧ Rd_entry_d z y V ∧ M.mem z X) → M.mem u X) :
    ∀ j, M.mem j a → ∀ u, M.mem u R → Rd_entry_d u j G → M.mem u X := by
  obtainₛ P,cut := ⟪i ∈ a | ∃ y ∈ R, rd_entry0_sat_l(y,i,G) ∧ ¬ y ∈ X⟫
  intro j ja u ur uj
  apply Classical.byContradiction
  intro ux
  obtain ⟨i,ip,first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨ja,u,ur,uj,ux⟩⟩
  obtain ⟨ia,v,vr,vi,vx⟩ := (cut i).mp ip
  apply vx
  apply closed v vr
  intro y yr yv
  obtain ⟨z,zr,zy,k,ki,zk⟩ := ((rows i ia v vr).mp vi).2 y yr yv
  exact ⟨z,zr,zy,Classical.byContradiction fun bad =>
    first k ((cut k).mpr ⟨oa.transitive _ ia _ ki,z,zr,zk,bad⟩) ki⟩

include Z in
set_option maxHeartbeats 1150000 in
/-- The least positive fixed point of the two-step operation is a real
set in the original carrier, not merely a union of its real sets. -/
theorem gh_attract_fixed
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (wu : M.mem W U) (vu : M.mem V U) :
    ∃ D, M.mem D U ∧ M.MemberSubset D R ∧
      (∀ u, M.mem u R → (M.mem u D ↔ ∀ y, M.mem y R → Rd_entry_d y u W →
        ∃ z, M.mem z R ∧ Rd_entry_d z y V ∧ M.mem z D)) ∧
      ∀ X, (∀ u, M.mem u R →
        (∀ y, M.mem y R → Rd_entry_d y u W →
          ∃ z, M.mem z R ∧ Rd_entry_d z y V ∧ M.mem z X) → M.mem u X) →
        M.MemberSubset D X := by
  obtain ⟨G,b,gu,bz,rows,bnd⟩ := gh_attract_bound Z real idx xr hard wu vu
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have bu := ((ht b).mp (lim.1.transitive ζ zb b bz)).1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghAttractHit_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_attract_hit_delta .. }
  let ρ : Env M 2 := ⟨fun i => [b,G].get i,fun _ => b⟩
  obtain ⟨D,du,cut⟩ := plain_jensen_limit_separation Z lim tr lev (tu S su R rs) φ ρ
    (Fin.cases bu (Fin.cases gu (fun i => i.elim0)))
  have law u : M.mem u D ↔ M.mem u R ∧ GhAttractHit (M:=M) b G u := by
    rw [cut]
    simp only [φ,schema_read,ghAttractHit_sat_l Z.1]
    rfl
  refine ⟨D,du,fun u ud => ((law u).mp ud).1,?_,?_⟩
  · intro u ur
    constructor
    · intro ud y yr yu
      obtain ⟨_,i,ib,ui⟩ := (law u).mp ud
      obtain ⟨z,zr,zy,k,ki,zk⟩ := ((rows i (lz.1.transitive _ bz _ ib) u ur).mp ui).2 y yr yu
      exact ⟨z,zr,zy,(law z).mpr ⟨zr,k,(lz.1.mem bz).transitive _ ib _ ki,zk⟩⟩
    intro step
    apply Classical.byContradiction
    intro miss
    have ub : Rd_entry_d u b G := by
      refine (rows b bz u ur).mpr ⟨fun i ib ui => miss ((law u).mpr ⟨ur,i,ib,ui⟩),?_⟩
      intro y yr yu
      obtain ⟨z,zr,zy,zd⟩ := step y yr yu
      exact ⟨z,zr,zy,((law z).mp zd).2⟩
    exact KP.mem_irrefl_d K b (bnd u b ur bz ub)
  intro X cl u ud
  obtain ⟨ur,i,ib,ui⟩ := (law u).mp ud
  exact gh_attract_least Z lz.1 rows cl i (lz.1.transitive b bz i ib) u ur ui

#print axioms gh_attract_bound
#print axioms gh_attract_fixed
end UltimateL.Intro.RankMarker
