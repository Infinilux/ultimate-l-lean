import UltimateL_WoodinGHEscapeBound
import UltimateL_WoodinGHWilsonPool

/-! Recover the measure on its exact finite power by testing the
votes on names of all its subsets. The dimension is part of the real code. -/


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
variable (ultra : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (sub : M.MemberSubset X D)
variable (esc : M.IsSetFunctionFromTo J F R R)
    (miss : ∀ c r, Rd_entry_d c r F → ∀ d, M.mem d D → ¬ GhPattern Z w R N L G c d r)
variable (cover : ∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G)
    (space : Fseq_space_d J w P D)

include Z chart ultra in
theorem gh_vote_read (ax : M.MemberSubset A X) (ya : Rd_entry_d y A G) :
    GhVote (M := M) G y U ↔ M.mem A U := by
  refine ⟨?_,fun au => ⟨A,au,fun d da => ⟨A,ya,da⟩⟩⟩
  rintro ⟨B,bu,read⟩
  apply ultra.1.2.2.1 B A bu _ ax
  intro d db
  obtain ⟨C,yc,dc'⟩ := read d db
  exact (chart.2 y C A yc ya) ▸ dc'

include Z chart ultra sub cover in
theorem gh_vote_unique {V : M.Domain}
    (uv : Maximal_d (ℳ := M) X V)
    (a : GhVoteCode (M := M) R L G B U c) (b : GhVoteCode (M := M) R L G B V c) :
    U = V := by
  apply Z.1.eq_of_same_members
  intro A
  by_cases ax : M.MemberSubset A X
  · obtain ⟨y,yr,ya⟩ := cover A (fun d da => sub d (ax d da))
    have same := (a y yr).trans (b y yr).symm
    rw [gh_vote_read Z chart ultra ax ya,gh_vote_read Z chart uv ax ya] at same
    exact ⟨fun au => Classical.byContradiction fun av => same.mpr av au,
      fun av => Classical.byContradiction fun au => same.mp au av⟩
  exact ⟨fun au => (ax (ultra.1.1 A au)).elim,fun av => (ax (uv.1.1 A av)).elim⟩

include Z space in
theorem gh_words_inside (nw : M.mem n w) (xs : Rq_words_d n P X) : M.MemberSubset X D :=
  fun d dx => (space d).mpr ⟨n,nw,fn0_function_l K ((xs d).mp dx)⟩

include real chart cover space in
set_option maxHeartbeats 1800000 in
theorem gh_measure_cover_of_vote_codes
    (codes : ∀ n, M.mem n w → ∀ U, GhPoolEntry (M := M) w P n U →
      ∃ c, M.mem c R ∧ GhVoteCode (M := M) R L G B U c) :
    GhMeasureCover Z w R P := by
  obtainₛ Y,pow := ⟪𝒫(D)⟫
  obtainₛ T,pow' := ⟪𝒫(Y)⟫
  obtainₛ W,un := ⟪R ∪ T⟫
  obtainₛ H,rel,read := ⟪p,U ∈ W | p ∈ R ∧ ∃ c ∈ R, ∃ n ∈ w,
    GhProbeKey(w,c,n,p) ∧ GhPoolEntry(w,P,n,U) ∧ GhVoteCode(R,L,G,B,U,c)⟫ using J
  refine ⟨H,⟨rel.1,?_⟩,?_⟩
  · intro p U V pu pv
    obtain ⟨_,_,pr,c,cr,n,nw,key,⟨X,xs,u,_⟩,a⟩ := (read p U).mp pu
    obtain ⟨_,_,_,d,dr,m,_,key',⟨X',xs',v,_⟩,b⟩ := (read p V).mp pv
    obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real cr dr pr key key'
    obtain rfl := Z.1.eq_of_same_members X X' fun t => (xs t).trans (xs' t).symm
    exact gh_vote_unique Z chart u (gh_words_inside Z space nw xs) cover v a b
  · rintro n nw U ⟨X,xs,u,h⟩
    have sub := gh_words_inside Z space nw xs
    have ut := (pow' U).mpr fun A au => (pow A).mpr fun d da => sub d (u.1.1 A au d da)
    obtain ⟨c,cr,code⟩ := codes n nw U ⟨X,xs,u,h⟩
    obtain ⟨p,pr,key⟩ := gh_probe_key Z real cr nw
    exact ⟨p,pr,(read p U).mpr ⟨(un p).mpr (.inl pr),(un U).mpr (.inr ut),
      pr,c,cr,n,nw,key,⟨X,xs,u,h⟩,code⟩⟩

include real ad resp chart esc miss cover space in
set_option maxHeartbeats 1800000 in
theorem gh_measure_coding : GhMeasureCover Z w R P := by
  obtain ⟨B,diag⟩ := gh_escape_diagonal Z w R N F
  apply gh_measure_cover_of_vote_codes Z real chart cover space (B := B) (L := L)
  rintro n nw U ⟨X,xs,u,h⟩
  exact gh_vote_code Z real ad resp u h (gh_words_inside Z space nw xs) esc miss diag

#print axioms gh_measure_cover_of_vote_codes
#print axioms gh_vote_read
#print axioms gh_vote_unique
#print axioms gh_words_inside
#print axioms gh_measure_coding
end UltimateL.Intro.RankMarker
