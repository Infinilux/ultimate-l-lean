import UltimateL_WoodinGHSliceReads

/-! Rows indexed by internal naturals and the relation omitting every ordinal column. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}

variable (th : Theta J R θ) (pt : M.mem P θ) (space : Fseq_space_d J w P D)

set_predicate GhReadsColumn / ghReadsColumn_m (w R D G Y a d) in M using Z, J, Z.1 :=
  ⟪d ∈ D ∧ ∀ y ∈ R, ∀ v ∈ R, GhSplit(w,y,v,a) →
    (y ∈ Y ↔ ∃ B, rd_entry0_sat_l(v,B,G) ∧ d ∈ B)⟫

set_predicate GhIncidence / ghIncidence_m (w R D G Y) in M using Z, J, Z.1 :=
  ⟪(∀ a ∈ R, ∃ d, GhReadsColumn(w,R,D,G,Y,a,d)) ∧
    ∀ d ∈ D, ∃ a ∈ R, GhReadsColumn(w,R,D,G,Y,a,d)⟫

set_predicate GhRowHit / ghRowHit_m (w R N G s k d) in M using Z, J, Z.1 :=
  ⟪∃ v ∈ R, GhUnpack(w,N,s,k,v) ∧ ∃ B, rd_entry0_sat_l(v,B,G) ∧ d ∈ B⟫

set_predicate GhRowPattern / ghRowPattern_m (w R N G s d r) in M using Z, J, Z.1 :=
  ⟪∀ k ∈ w, GhBit(w,N,r,k) ↔ GhRowHit(w,R,N,G,s,k,d)⟫

set_predicate GhAvoidRows / ghAvoidRows_m (w R D N G A) in M using Z, J, Z.1 :=
  ⟪∀ s r, rd_entry0_sat_l(s,r,A) ↔ s ∈ R ∧ r ∈ R ∧
    ∀ d ∈ D, ¬ GhRowPattern(w,R,N,G,s,d,r)⟫

include real ad dc np in
set_option maxHeartbeats 1500000 in
theorem gh_row_miss (ord : M.IsOrdinal η) (inj : M.IsSetInjectionFromTo J H D η)
    (G c : M.Domain) :
    ∃ r, M.mem r R ∧ ∀ d, M.mem d D → ¬ GhRowPattern Z w R N G c d r := by
  obtainₛ C,un := ⟪η ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,r ∈ C | r ∈ R ∧ ∃ d ∈ D, rd_entry0_sat_l(d,i,H) ∧
    GhRowPattern(w,R,N,G,c,d,r)⟫ using J
  have unique i x y (ix : Rd_entry_d i x T) (iy : Rd_entry_d i y T) : x = y := by
    obtain ⟨_,_,xr,d,_,di,h⟩ := (read i x).mp ix
    obtain ⟨_,_,yr,e,_,ei,k⟩ := (read i y).mp iy
    obtain rfl := inj.2 d e i di ei
    exact gh_bit_unique Z real np xr yr fun u uw => (h u uw).trans (k u uw).symm
  obtain ⟨r,rr,miss⟩ := gh_no_real_list Z real ad dc ord unique
  refine ⟨r,rr,fun d dd h => ?_⟩
  obtain ⟨i,ie,di⟩ := inj.1.2.2 d dd
  exact miss ⟨i,ie,(read i r).mpr ⟨(un i).mpr (.inl ie),(un r).mpr (.inr rr),rr,d,dd,di,h⟩⟩

include real ad dc np th pt space in
theorem gh_row_relation (G : M.Domain) :
    ∃ A, GhAvoidRows Z w R D N G A ∧ GhTotalPairs (M := M) R A := by
  obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive κ kt w wk
  obtain ⟨ν,vt,inf,pv,_⟩ := ZF.common_cardinal_l J Z th.1 wt pt pt
  obtain ⟨H,inj⟩ := ZF.fseq_bound_l J Z real.1 inf pv space
  obtainₛ A,_rel,read := ⟪c,r ∈ R | ∀ d ∈ D, ¬ GhRowPattern(w,R,N,G,c,d,r)⟫ using J
  refine ⟨A,read,fun c cr => ?_⟩
  obtain ⟨r,rr,miss⟩ := gh_row_miss Z real ad dc np (th.1.mem vt) inj G c
  exact ⟨r,rr,(read c r).mpr ⟨cr,rr,miss⟩⟩


#print axioms gh_row_miss
#print axioms gh_row_relation
end UltimateL.Intro.RankMarker
