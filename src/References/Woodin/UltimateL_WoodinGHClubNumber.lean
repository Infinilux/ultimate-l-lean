import UltimateL_WoodinGHClubWords

/-! Recover the canonical injection of all finite words by a bounded test
on the ambient product, using the finite square and fold witnesses. -/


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

variable {R U V D E P G H f g : M.Domain}

set_predicate GhClubNumber / ghClubNumber_m (T w B p) in M using K, Z.1 :=
  ⟪∃ s ∈ T, ∃ c ∈ w, kpair0_sat_l(p,s,c) ∧
    ∃ t ∈ B, ∃ X ∈ B, ∃ η ∈ B, ∃ P ∈ B, ∃ H ∈ B, Oc_nat_seq_d(t,X,η,P,H,s,c)⟫

theorem gh_club_number_delta {n} (T w B p : Term n) : (ghClubNumber_m T w B p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ (oc_nat_seq_delta_l ..))))))))

include Z in
theorem gh_club_word_index (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (bc : M.mem B C) (tb : M.TransitiveSet B)
    (rb : Rd_closed_d B) (wb : M.MemberSubset w B)
    (tc : M.mem T C) (space : Fseq_space_d J w w T) :
    ∃ E, M.mem E C ∧ Gs_index_d w T E := by
  obtain ⟨E,index⟩ := gs_number_exists_l J Z hw space
  obtain ⟨P,pc,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) tc wc
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghClubNumber_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_club_number_delta .. }
  let ρ : Env M 3 := ⟨fun i => [T,w,B].get i,fun _ => T⟩
  obtain ⟨G,gc,cut⟩ := plain_jensen_limit_separation Z lim tr lev pc ψ ρ
    (Fin.cases tc (Fin.cases wc (Fin.cases bc (fun i => i.elim0))))
  have law p : M.mem p G ↔ M.mem p P ∧ GhClubNumber (M:=M) T w B p := by
    rw [cut]
    simp only [ψ,schema_eval,ghClubNumber_sat_l Z]
    rfl
  have eq : G = E := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pg
      obtain ⟨_,s,st,c,_,pair,_,_,_,_,_,_,_,_,_,_,cert⟩ := (law p).mp pg
      obtain ⟨q,hq,qe⟩ := (index.codes s c).mpr ⟨st,(cert.sound_l Z hw).1⟩
      exact (kpair_unique_l M Z.1 hq pair) ▸ qe
    intro pe
    obtain ⟨s,st,c,cw,pair⟩ := (fn0_of_function_l K index.function.1).1 p pe
    obtain ⟨n,nw,fn⟩ := (space s).mp st
    have code := ((index.codes s c).mp ⟨p,pair,pe⟩).2
    exact (law p).mpr ⟨(prod p).mpr ⟨s,st,c,cw,pair⟩,s,st,c,cw,pair,
      gh_club_word_witness Z hw tb rb wb nw fn code⟩
  exact ⟨E,eq ▸ gc,(gs_index_iff_l K).mpr index.function⟩

#print axioms gh_club_number_delta
#print axioms gh_club_word_index
end UltimateL.Intro.RankMarker
