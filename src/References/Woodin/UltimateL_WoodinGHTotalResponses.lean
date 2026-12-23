import UltimateL_WoodinGHSliceReads

/-! Totalizing evaluation of continuous codes leaves every valid code unchanged. -/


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

set_predicate GhSingleResponse / ghSingleResponse_m (R T c p v) in M :=
  ⟪GhRun(T,c,p,v) ∧ ∀ u ∈ R, GhRun(T,c,p,u) → GhEqual(u,v)⟫

set_predicate GhDefaultResponse / ghDefaultResponse_m (R T c p v) in M :=
  ⟪GhSingleResponse(R,T,c,p,v) ∨
    (GhEqual(v,c) ∧ ¬ ∃ u ∈ R, GhSingleResponse(R,T,c,p,u))⟫

def GhTotalResponses (R L : M.Domain) : Prop :=
  ∀ c, M.mem c R → ∀ p, M.mem p R → ∃ v, M.mem v R ∧ GhRun (M := M) L c p v ∧
    ∀ u, M.mem u R → GhRun (M := M) L c p u → v = u

include real in
set_option maxHeartbeats 1700000 in
theorem gh_total_responses : ∃ L, GhResponses (M := M) w R L ∧ GhTotalResponses (M := M) R L := by
  obtain ⟨T,rep⟩ := gh_responses Z real
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ W,rw := ⟪X ∪ R⟫
  obtainₛ L,_rel,read := ⟪q,v ∈ W | ∃ c ∈ R, ∃ p ∈ R,
    kpair0_sat_l(q,c,p) ∧ GhDefaultResponse(R,T,c,p,v)⟫ using J
  have law c (cr : M.mem c R) p (pr : M.mem p R) v (vr : M.mem v R) :
      GhRun (M := M) L c p v ↔ GhDefaultResponse (M := M) R T c p v := by
    constructor
    · rintro ⟨q,cp,qv⟩
      obtain ⟨_,_,_,_,_,_,d,h⟩ := (read q v).mp qv
      obtain ⟨rfl,rfl⟩ := J.injective cp d
      exact h
    · intro h
      obtain ⟨q,cp⟩ := J.total c p
      exact ⟨q,cp,(read q v).mpr ⟨(rw q).mpr (.inl ((prod q).mpr ⟨c,cr,p,pr,cp⟩)),
        (rw v).mpr (.inr vr),c,cr,p,pr,cp,h⟩⟩
  have total : GhTotalResponses (M := M) R L := by
    intro c cr p pr
    by_cases yes : ∃ v, M.mem v R ∧ GhSingleResponse (M := M) R T c p v
    · obtain ⟨v,vr,h⟩ := yes
      refine ⟨v,vr,(law c cr p pr v vr).mpr (.inl h),fun u ur hu => ?_⟩
      rcases (law c cr p pr u ur).mp hu with k|k
      · exact k.2 v vr h.1
      exact (k.2 ⟨v,vr,h⟩).elim
    · refine ⟨c,cr,(law c cr p pr c cr).mpr (.inr ⟨rfl,yes⟩),fun u ur hu => ?_⟩
      exact ((law c cr p pr u ur).mp hu).elim (fun k => (yes ⟨u,ur,k⟩).elim)
        (fun k => k.1.symm)
  refine ⟨L,?_,total⟩
  intro f mf
  obtain ⟨c,cr,h⟩ := rep f mf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  have forward u (ur : M.mem u R) (xu : Rd_entry_d x u f) : GhRun (M := M) L c x u :=
    (law c cr x xr u ur).mpr (.inl ⟨(h x u xr ur).mpr xu,fun v vr e =>
      (fn0_function_l K mf.1).1.2 x v u ((h x v xr vr).mp e) xu⟩)
  refine ⟨fun hit => ?_,forward y yr⟩
  obtain ⟨u,ur,xu⟩ := mf.1.2.1 x xr
  obtain ⟨_,_,_,unique⟩ := total c cr x xr
  exact ((unique u ur (forward u ur xu)).symm.trans (unique y yr hit)) ▸ xu

#print axioms gh_total_responses
end UltimateL.Intro.RankMarker
