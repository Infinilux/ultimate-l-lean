import UltimateL_WoodinGHCodingChoices
import UltimateL_WoodinSameRealsSequences

/-! Countable closures of single reals under continuous responses
and unpacking countable sequences. Use only single-valued runs. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

set_predicate GhUnpack / ghUnpack_m (ω N x i y) in M using Z, J, Z.1 :=
  ⟪∀ j ∈ ω, ∀ p ∈ ω, rd_entry0_sat_l(j,p,y) ↔
    ∃ k ∈ ω, Np_d(N,i,j,k) ∧ rd_entry0_sat_l(k,p,x)⟫

set_predicate GhOperation / ghOperation_m (ω R N P o i c x y) in M using Z, J, Z.1 :=
  ⟪(GhEqual(i,o) ∧ GhRun(P,c,x,y) ∧ ∀ b ∈ R, GhRun(P,c,x,b) → GhEqual(b,y)) ∨
    ∃ j ∈ ω, Formula.satisfies_isSuccessor_iff(i,j) ∧ GhUnpack(ω,N,x,j,y)⟫

set_predicate GhClosedReals / ghClosedReals_m (ω R N P o X) in M using Z, J, Z.1 :=
  ⟪X ⊆ R ∧ ∀ i ∈ ω, ∀ c ∈ X, ∀ x ∈ X, ∀ y ∈ R, GhOperation(ω,R,N,P,o,i,c,x,y) → y ∈ X⟫

include real in
theorem gh_unpack_unique {x i y z} (yr : M.mem y R) (zr : M.mem z R)
    (h : GhUnpack Z ω N x i y) (k : GhUnpack Z ω N x i z) : y = z := by
  have f := (real.2 y).mp yr
  have g := (real.2 z).mp zr
  apply Z.1.eq_of_same_members
  intro q
  constructor
  · intro qy
    obtain ⟨j,p,jp⟩ := f.1.1 q qy
    have e : Rd_entry_d (M := M) j p y := ⟨q,jp,qy⟩
    obtain ⟨jw,pw⟩ := (fn0_of_function_l K f).bound_l e
    obtain ⟨r,rp,rz⟩ := (k j jw p pw).mpr ((h j jw p pw).mp e)
    exact J.unique rp jp ▸ rz
  · intro qz
    obtain ⟨j,p,jp⟩ := g.1.1 q qz
    have e : Rd_entry_d (M := M) j p z := ⟨q,jp,qz⟩
    obtain ⟨jw,pw⟩ := (fn0_of_function_l K g).bound_l e
    obtain ⟨r,rp,ry⟩ := (h j jw p pw).mpr ((k j jw p pw).mp e)
    exact J.unique rp jp ▸ ry

include real zero in
theorem gh_operation_unique {c x i y z} (yr : M.mem y R) (zr : M.mem z R)
    (h : GhOperation Z ω R N P o i c x y) (k : GhOperation Z ω R N P o i c x z) : y = z := by
  rcases h with ⟨rfl,cy,_⟩|⟨j,jw,s,u⟩
  · rcases k with ⟨_,_,uniq⟩|⟨j,_,s,_⟩
    · exact uniq y yr cy
    · exact (zero j s.predecessor_mem).elim
  · rcases k with ⟨eq,_,_⟩|⟨l,_,r,v⟩
    · exact (zero j (eq ▸ s.predecessor_mem)).elim
    · obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((real.1.isOrdinal K).mem jw) s r
      exact gh_unpack_unique Z real yr zr u v

include real np in
theorem gh_pack_sequence {f} (ff : Fn0_d (M := M) ω R f) :
    ∃ a, M.mem a R ∧ ∀ X, GhClosedReals Z ω R N P o X → M.mem a X →
      ∀ i y, Rd_entry_d i y f → M.mem y X := by
  obtain ⟨x,fx,read⟩ := real_sequence_flatten Z real np ff
  refine ⟨x,(real.2 x).mpr (fn0_function_l K fx),fun S cl xs i y iy => ?_⟩
  obtain ⟨iw,yr⟩ := ff.bound_l iy
  obtain ⟨j,s,jw⟩ := real.1.1.2 i iw
  exact cl.2 j jw x xs x xs y yr (.inr ⟨i,iw,s,read i y iy⟩)

#print axioms gh_unpack_unique
#print axioms gh_operation_unique
#print axioms gh_pack_sequence
end UltimateL.Intro.RankMarker
