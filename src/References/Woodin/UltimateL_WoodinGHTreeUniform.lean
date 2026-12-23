import UltimateL_WoodinGHFiberPick

/-! Uniformization of an arbitrary total Suslin relation on Baire space.
The ordinal alphabet need not lie below Theta. -/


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
variable {I p v t u l h : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (split : GhDigits Z w l h)

set_predicate GhProjectedPairs / ghProjectedPairs_m (w R p Q H T A) in M using Z, Z.1, J :=
  ⟪∀ x ∈ R, ∀ c ∈ R, ∀ r ∈ R, GhSplit(w,x,c,r) →
    (tp_projection_sat_l(w,w,Q,H,T,x) ↔ rd_entry0_sat_l(c,r,A))⟫

set_predicate GhFiberOutput / ghFiberOutput_m (w p Q T l h I N c r) in M using Z, Z.1, J :=
  ⟪∃ x, GhFiberPick(w,p,Q,T,l,I,N,c,x) ∧ Re_d(h,x,r)⟫

include real op pair space in
set_option maxHeartbeats 1700000 in
theorem gh_tree_uniformize (test : GhProjectedPairs Z w R p Q H T A)
    (total : ∀ c, M.mem c R → ∃ r, M.mem r R ∧ Rd_entry_d c r A) :
    ∃ F, M.IsSetFunctionFromTo J F R R ∧ ∀ c r, Rd_entry_d c r F → Rd_entry_d c r A := by
  obtain ⟨l,h,clock⟩ := gh_clock_exists Z real.1
  have split : GhDigits Z w l h :=
    ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
  obtain ⟨N,inj,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨I,fi,idn⟩ := fn0_identity_l K w
  obtainₛ (point) F,ff,read := ⟪c ∈ R ↦ r ∈ R | GhFiberOutput(w,p,Q,T,l,h,I,N,c,r)⟫ using J
  case value =>
    intro c cr
    obtain ⟨r,rr,hit⟩ := total c cr
    obtain ⟨x,xr,sp⟩ := gh_split_pair Z real cr rr
    obtain ⟨y,branch⟩ := gh_play_branch Z pair space (fn0_of_function_l K ((real.2 x).mp xr))
      ((test x xr c cr r rr sp).mpr hit)
    obtain ⟨_,_,clock',a,_⟩ := sp
    obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 split clock'
    obtain ⟨b,pick⟩ := gh_fiber_pick Z real op split.1 cr (I := I)
      (fun i iw => (idn i i).mpr ⟨iw,rfl⟩) (fn0_function_l K fi).1.2 inj
      (T := T) (Q := Q) ⟨x,y,branch,a⟩
    obtain ⟨_,bf,_⟩ := pick.1
    obtain ⟨v,vf,bv⟩ := re_exists_l J Z split.2.1 (fn0_function_l K bf.1)
    refine ⟨v,(real.2 v).mpr vf,⟨b,pick,bv⟩,?_⟩
    rintro u ⟨d,alt,du⟩
    obtain rfl := gh_fiber_unique Z pick alt
    exact re_unique_l J Z.1 bv du
  refine ⟨F,ff,fun c r val => ?_⟩
  obtain ⟨cr,x,pick,xr⟩ := (read c r).mp val
  obtain ⟨t,branch,xc⟩ := pick.1
  exact (test x ((real.2 x).mpr (fn0_function_l K branch.1)) c cr r (ff.output_mem_of_pairMember val)
    ⟨l,h,split,xc,xr⟩).mp (gh_play_projects_real Z real.1 pair space branch)

#print axioms gh_tree_uniformize
end UltimateL.Intro.RankMarker
