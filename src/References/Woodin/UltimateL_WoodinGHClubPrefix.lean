import UltimateL_WoodinGHExitRegular
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend
import UltimateL_WoodinGHLimitRud
import UltimateL_WoodinGHSelectedLimit

/-! A bounded search for the exact recursion prefix. The common bound contains
certificates for earlier indices, with no collection assumption on the carrier. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable (φ : S1_binary 1)

set_predicate GhClubRecRow / ghClubRecRow_m (T a B p) in M using φ :=
  ⟪∃ i ∈ a, ∃ y ∈ B, kpair0_sat_l(p,i,y) ∧
    ∃ W ∈ B, S1_binary.matrix_anchor_l(constₛ(1,T),i,y,W,T)⟫

theorem gh_club_row_delta {n} (T a B p : Term n) : (ghClubRecRow_m φ T a B p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (φ.matrix.delta0.bind_l _))))

set_option maxHeartbeats 950000 in
include Z in
theorem gh_club_prefix_graph (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (ab : M.mem a B) (ut : M.mem T B)
    (single : ∀ f y z, φ.schema.denote (ja_env_l T) f y → φ.schema.denote (ja_env_l T) f z → y = z)
    (old : ∀ i, M.mem i a → ∃ y, Si_cert_d B (rc_value_s φ) (ja_env_l T) i y) :
    ∃ F, M.mem F C ∧ M.MemberSubset F B ∧ Fn0_d a B F ∧
      ∀ i y, Rd_entry_d i y F ↔ M.mem i a ∧ Rc_value_d φ (ja_env_l T) i y := by
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghClubRecRow_m (rc_value_s φ) (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_club_row_delta .. }
  let ρ : Env M 3 := ⟨fun i => [T,a,B].get i,fun _ => T⟩
  obtain ⟨G,gc,filter⟩ := rd_bounded_filter_l K rc tc bc tb ψ ρ (by
    exact Fin.cases ⟨tc B bc T ut,tb T ut⟩ (Fin.cases ⟨tc B bc a ab,tb a ab⟩
      (Fin.cases ⟨bc,fun _ => id⟩ (fun i => i.elim0))))
  have cut p : M.mem p G ↔ M.mem p B ∧ GhClubRecRow (rc_value_s φ) T a B p := by
    rw [filter]
    simp only [ψ, schema_eval, ghClubRecRow_sat_l _ Z.1]
    rfl
  have entry i y : Rd_entry_d i y G ↔ M.mem i a ∧ Rc_value_d φ (ja_env_l T) i y := by
    constructor
    · rintro ⟨p,pair,pg⟩
      obtain ⟨_,j,ja,z,_,hp,D,_,cert⟩ := (cut p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair hp
      exact ⟨ja,(rc_value_sat_l Z.1 ..).mp ((S1_binary.sat_l ..).mpr ⟨D,cert⟩)⟩
    · rintro ⟨ia,val⟩
      obtain ⟨z,hz⟩ := old i ia
      have eq := rc_value_unique_l P₀ φ (ja_env_l T) single val ((rc_value_sat_l Z.1 ..).mp hz.sound_l)
      subst z
      obtain ⟨D,db,_,yd,cert⟩ := hz
      have yb := tb D db y yd
      obtain ⟨p,hp⟩ := J.total i y
      have pb := rb .opair i y i (tb a ab i ia) yb (tb a ab i ia) p (rd_opair_value_l Z.1 hp)
      exact ⟨p,hp,(cut p).mpr ⟨pb,i,ia,y,yb,hp,D,db,cert⟩⟩
  refine ⟨G,gc,fun p h => ((cut p).mp h).1,⟨?_,?_,?_⟩,entry⟩
  · intro p pg
    obtain ⟨_,i,ia,y,yb,hp,_⟩ := (cut p).mp pg
    exact ⟨i,ia,y,yb,hp⟩
  · intro i ia
    obtain ⟨y,cert⟩ := old i ia
    have val := (rc_value_sat_l Z.1 ..).mp cert.sound_l
    obtain ⟨D,db,_,yd⟩ := cert.enclosed_l
    exact ⟨y,tb D db y yd,(entry i y).mpr ⟨ia,val⟩⟩
  · intro i _ y _ z _ iy iz
    exact rc_value_unique_l P₀ φ (ja_env_l T) single ((entry i y).mp iy).2 ((entry i z).mp iz).2

#print axioms gh_club_row_delta
#print axioms gh_club_prefix_graph
end UltimateL.Intro.RankMarker
