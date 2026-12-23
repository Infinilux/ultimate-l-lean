import UltimateL_WoodinGHUBForcingCutoff
import UltimateL_WoodinGHUBLeftmostAbsolute
import UltimateL_WoodinLeftmostScaleNorms
import UltimateL_WoodinGHTraceScaleJoin

/-! The exact source interface left by Steel DMT 4.3. If a fixed actual
ordinal tree for the set has comparison rows produced up to the Woodin
forcing-size cutoff, those actual leftmost coordinates yield the required
externally coded scale. All rows are collected by unique Replacement.
This file does not assume nor assert that an arbitrary Suslin tree has
the special comparison-tree production property. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}}

section Formula
variable (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhUBLeftScaleRow / ghUBLeftScaleRow_m (w R Q F T i A) in M using Z, Z.1, J :=
  ⟪∀ d, d ∈ A ↔ d ∈ R ∧ ∃ x y, GhSplit(w,d,x,y) ∧ GhUBLeftLE(w,Q,F,T,x,y,i)⟫
end Formula

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2700000 in
theorem gh_individuallyUBScale_of_leftmost_rows {w R B κ Q F T δ : M.Domain}
    (real : Baire_d J w R) (oκ : M.IsOrdinal κ)
    (pair : M.IsCartesianProduct J Q w κ) (space : Fseq_space_d J w Q F)
    (proj : ∀ x, M.mem x B ↔ Tp_projection_d J w w Q F T x)
    (cutoff : ∀ A, M.MemberSubset A R → GhTreeUBAt Z w A δ → UniversalBaire (M:=M) w R A)
    (produce : ∀ i, M.mem i w → ∀ A, GhUBLeftScaleRow Z w R Q F T i A → GhTreeUBAt Z w A δ) :
    GhIndividuallyUBScale C w R B := by
  obtain ⟨U,V,S,ws,vf,read,lim,values⟩ :=
    leftmost_norm_vector_function_with_read Z real.1 oκ pair (T:=T) space
  obtain rfl : U=B := Z.1.eq_of_same_members _ _ (fun x => (read x).trans (proj x).symm)
  have digit {x g i a} (xg : Rd_entry_d x g V) :
      Rd_entry_d i a g ↔ GhUBLeftDigit Z w Q F T x i a := by
    obtain ⟨gf,p,pl,zip⟩ := (values x g).mp xg
    constructor
    · intro ia
      obtain ⟨d,_,id'⟩ := pl.1.2.2.1.2.2 i (gf.bound_l ia).1
      obtain ⟨u,code⟩ := J.total d a
      exact ⟨p,u,d,pl,(zip i u).mpr ⟨d,a,id',ia,code⟩,code⟩
    · rintro ⟨q,u,d,ql,iu,code⟩
      obtain rfl := gh_chart_leftmost_unique Z real.1 oκ pair pl ql
      obtain ⟨d',a',_,ia,code'⟩ := (zip i u).mp iu
      exact (J.injective code' code).2 ▸ ia
  obtainₛ P,power := ⟪𝒫(R)⟫
  obtainₛ (point) H,hf,hread := ⟪i ∈ w ↦ A ∈ P | GhUBLeftScaleRow(w,R,Q,F,T,i,A)⟫ using J
  case value =>
    intro i iw
    obtainₛ A,ar := ⟪d ∈ R | ∃ x y, GhSplit(w,d,x,y) ∧ GhUBLeftLE(w,Q,F,T,x,y,i)⟫
    have rel : GhUBLeftScaleRow Z w R Q F T i A := ar
    refine ⟨A,(power A).mpr (fun d da => ((ar d).mp da).1),rel,fun B br => ?_⟩
    exact Z.1.eq_of_same_members A B (fun d => (ar d).trans (br d).symm)
  refine ⟨κ,S,V,H,P,oκ,ws,vf,lim,fn0_of_function_l K hf,?_,?_⟩
  · intro i A iA
    obtain ⟨iw,ar⟩ := (hread i A).mp iA
    have sub : M.MemberSubset A R := fun d dA => ((ar d).mp dA).1
    exact ⟨sub,cutoff A sub (produce i iw A ar)⟩
  · intro i A d x y g h a b iA dr _ _ split xg yh ia ib
    have ar := ((hread i A).mp iA).2
    constructor
    · intro dA
      obtain ⟨_,x',y',sp,α,β,dx,dy,cmp⟩ := (ar d).mp dA
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split sp
      obtain rfl := ((ws g).mp (vf.output_mem_of_pairMember xg)).1.2 _ _ _ ia ((digit xg).mpr dx)
      obtain rfl := ((ws h).mp (vf.output_mem_of_pairMember yh)).1.2 _ _ _ ib ((digit yh).mpr dy)
      exact cmp.imp (Z.1.eq_of_same_members a b) id
    · intro cmp
      exact (ar d).mpr ⟨dr,x,y,split,a,b,(digit xg).mp ia,(digit yh).mp ib,
        cmp.imp (fun (eq : a=b) d => eq ▸ Iff.rfl) id⟩

/-- A source-specific formulation of the actual remaining DMT input:
produce bounded complementing trees for the leftmost comparison rows
of a single tree projecting to the given set, at each Woodin cutoff.
Globalization and assembling the internal scale are now theorems. -/
theorem gh_individuallyUBScale_of_source_tree_production {w R B : M.Domain}
    (real : Baire_d J w R) (pc : Wd_proper_d J)
    (source : ∀ δ, Woodin_d J δ → ∃ κ Q F T,
      M.IsOrdinal κ ∧ M.IsCartesianProduct J Q w κ ∧ Fseq_space_d J w Q F ∧ Tree_d F T ∧
      (∀ x, M.mem x B ↔ Tp_projection_d J w w Q F T x) ∧
      ∀ i, M.mem i w → ∀ A, GhUBLeftScaleRow Z w R Q F T i A → GhTreeUBAt Z w A δ) :
    GhIndividuallyUBScale C w R B := by
  obtain ⟨δ,wd,cutoff⟩ := gh_universal_baire_woodin_cutoff Z C real pc
  obtain ⟨κ,Q,F,T,oκ,pair,space,_,pr,produce⟩ := source δ wd
  exact gh_individuallyUBScale_of_leftmost_rows C real oκ pair space pr
    (fun A sub h => (cutoff A sub).mp h) produce

#print axioms gh_individuallyUBScale_of_leftmost_rows
#print axioms gh_individuallyUBScale_of_source_tree_production
end UltimateL.Intro.RankMarker
