import UltimateL_WoodinGHPullPick
import UltimateL_WoodinGHPatternLevels

/-! A continuous reduction into an ordinal projection suffices for uniformization, with no bound on the alphabet. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}

variable {p : M.Domain} (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (cont : Map (M := M) w R f)

set_predicate GhPullOutput / ghPullOutput_m (w p Q T f l h I N c r) in M using Z, Z.1, J :=
  ⟪∃ x, GhPullPick(w,p,Q,T,f,l,I,N,c,x) ∧ Re_d(h,x,r)⟫

include real op in
set_option maxHeartbeats 2000000 in
theorem gh_choice_of_reduced_tree (total : GhTotalPairs (M := M) R A)
    (rel : GhPairRelation Z w R A C) (red : Reduces (M := M) w R C E)
    (proj : GhOrdinaryProjection Z w p E) : GhChoiceGraph Z R A := by
  obtain ⟨f,map,law⟩ := red
  obtain ⟨Q,H,T,pair,space,_,test⟩ := proj
  obtain ⟨l,h,clock⟩ := gh_clock_exists Z real.1
  have split : GhDigits Z w l h :=
    ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
  obtain ⟨N,inj,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨I,fi,idn⟩ := fn0_identity_l K w
  obtainₛ (point) F,ff,read := ⟪c ∈ R ↦ r ∈ R | GhPullOutput(w,p,Q,T,f,l,h,I,N,c,r)⟫ using J
  case value =>
    intro c cr
    obtain ⟨r,rr,hit⟩ := total c cr
    obtain ⟨x,xr,sp⟩ := gh_split_pair Z real cr rr
    obtain ⟨u,ur,xu⟩ := map.1.2.1 x xr
    have uf := fn0_of_function_l K ((real.2 _).mp ur)
    have yes := (law x xr u ur xu).mp ((rel x xr c cr r rr sp).mpr hit)
    obtain ⟨y,branch⟩ := gh_play_branch Z pair space uf ((test u uf).mpr yes)
    obtain ⟨_,_,clock',a,_⟩ := sp
    obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 split clock'
    obtain ⟨b,pick⟩ := gh_pull_pick Z real op map split.1 cr (I := I)
      (fun i iw => (idn i i).mpr ⟨iw,rfl⟩) (fn0_function_l K fi).1.2 inj
      (T := T) (Q := Q) ⟨x,y,fn0_of_function_l K ((real.2 _).mp xr),branch.2.1,u,xu,branch,a⟩
    obtain ⟨_,bf,_⟩ := pick.1
    obtain ⟨v,vf,bv⟩ := re_exists_l J Z split.2.1 (fn0_function_l K bf)
    refine ⟨v,(real.2 v).mpr vf,⟨b,pick,bv⟩,?_⟩
    rintro a ⟨d,alt,da⟩
    obtain rfl := gh_pull_unique Z pick alt
    exact re_unique_l J Z.1 bv da
  refine ⟨F,ff,fun c r val => ?_⟩
  obtain ⟨cr,x,pick,xr⟩ := (read c r).mp val
  obtain ⟨t,xf,_,b,xb,branch,xc⟩ := pick.1
  have xR := (real.2 x).mpr (fn0_function_l K xf)
  have bR := (real.2 b).mpr (fn0_function_l K branch.1)
  exact (rel x xR c cr r (ff.output_mem_of_pairMember val) ⟨l,h,split,xc,xr⟩).mp
    ((law x xR b bR xb).mpr ((test b branch.1).mp
      (gh_play_projects_real Z real.1 pair space branch)))

#print axioms gh_choice_of_reduced_tree
end UltimateL.Intro.RankMarker
