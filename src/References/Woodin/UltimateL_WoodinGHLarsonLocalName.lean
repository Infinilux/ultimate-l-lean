import UltimateL_WoodinGHLarsonLocalFamily

/-! Canonical digit names on the actual (as yet unnumbered) local poset. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonDecidesDigit / ghLarsonDecidesDigit_m (P w p i a) in M :=
  ⟪p ∈ P ∧ i ∈ w ∧ a ∈ w ∧ ∀ x ∈ p, rd_entry0_sat_l(i,a,x)⟫

include Z in
theorem gh_larson_local_name_exists (P w : M.Domain) :
    ∃ τ, ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a := by
  obtainₛ W,ww := ⟪w × w⟫ using J
  obtainₛ A,pw := ⟪P × W⟫ using J
  obtainₛ τ,tt := ⟪u ∈ A | ∃ p ∈ P, ∃ i ∈ w, ∃ a ∈ w, ∃ t ∈ W,
       kpair0_sat_l(t,i,a) ∧ kpair0_sat_l(u,p,t) ∧ GhLarsonDecidesDigit(P,w,p,i,a)⟫ using J
  refine ⟨τ,fun p i a => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,u,hu,ut⟩
    obtain ⟨_,q,_,j,_,b,_,v,_,hv,uv,dec⟩ := (tt u).mp ut
    obtain ⟨rfl,rfl⟩ := J.injective hu uv
    obtain ⟨rfl,rfl⟩ := J.injective ht hv
    exact dec
  · intro dec
    obtain ⟨t,ht⟩ := J.total i a
    obtain ⟨u,hu⟩ := J.total p t
    have tw := (ww t).mpr ⟨i,dec.2.1,a,dec.2.2.1,ht⟩
    exact ⟨t,ht,u,hu,(tt u).mpr ⟨(pw u).mpr ⟨p,dec.1,t,tw,hu⟩,
      p,dec.1,i,dec.2.1,a,dec.2.2.1,t,tw,ht,hu,dec⟩⟩

include Z in
theorem gh_larson_local_digit_row {w X S U P Q B τ i Parts D p : M.Domain}
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (iw : M.mem i w) (dig : GhLarsonDigitPartition w X i Parts)
    (row : Rd_entry_d Parts D B) :
    M.mem p D ↔ ∃ a, GhLarsonNamePair τ p i a := by
  have row' := ((code.row Parts D).mp row).2
  constructor
  · intro pd
    obtain ⟨pp,c,cp,pc⟩ := (row' p).mp pd
    obtain ⟨_,a,aw,ca⟩ := (dig c).mp cp
    exact ⟨a,(name p i a).mpr ⟨pp,iw,aw,fun x xp => ((ca x).mp (pc x xp)).2⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨pp,_,aw,dec⟩ := (name p i a).mp ha
    obtain ⟨pX,x,xp⟩ := gh_larson_partition_forcing_condition Z code pp
    obtainₛ c,cc := ⟪u ∈ X | rd_entry0_sat_l(i,a,u)⟫ using J
    have xc := (cc x).mpr ⟨pX x xp,dec x xp⟩
    exact (row' p).mpr ⟨pp,c,(dig c).mpr ⟨⟨x,xc⟩,a,aw,cc⟩,
      fun u up => (cc u).mpr ⟨pX u up,dec u up⟩⟩

include Z in
theorem gh_larson_local_point_value {w X T H L F S U P Q B τ x G : M.Domain}
    (hw : M.IsOmega w) (real : Fn0_d w w x) (xx : M.mem x X)
    (fam : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (point : ∀ p, M.mem p G ↔ M.mem p P ∧ M.mem x p) :
    GhLarsonValueOn w τ G x := by
  intro i a
  constructor
  · intro xa
    obtain ⟨iw,aw⟩ := real.bound_l xa
    obtain ⟨Parts,ps,dp⟩ := fam.digit i iw
    obtainₛ c,cc := ⟪u ∈ X | rd_entry0_sat_l(i,a,u)⟫ using J
    have xc := (cc x).mpr ⟨xx,xa⟩
    have cP := (dp c).mpr ⟨⟨x,xc⟩,a,aw,cc⟩
    have cu := (code.generators c).mpr ⟨Parts,ps,cP⟩
    have cp := gh_larson_partition_forcing_generator Z code hw cu
      (fun u uc => ((cc u).mp uc).1) ⟨x,xc⟩
    exact ⟨iw,c,(point c).mpr ⟨cp,xc⟩,(name c i a).mpr
      ⟨cp,iw,aw,fun u uc => ((cc u).mp uc).2⟩⟩
  · rintro ⟨_,p,pg,pa⟩
    exact ((name p i a).mp pa).2.2.2 x ((point p).mp pg).2

#print axioms gh_larson_local_name_exists
#print axioms gh_larson_local_digit_row
#print axioms gh_larson_local_point_value
end UltimateL.Intro.RankMarker
