import UltimateL_WoodinGHVoteTransport
import UltimateL_WoodinGHCountableUnion

/-! Every union at the first uncountable failure is one actual vote. The same Martin image works for all unions, even when there is a real cover of all measures. -/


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
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (ultra : Maximal_d (ℳ := M) κ V) (cc : FilterZF.Cc_d w κ V)
    (tails : GhFinalSegments (M := M) κ V)
    (inj : M.IsSetInjectionFromTo J L κ X)
    (cols : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d i x G))

include real ad dc th ok small bad parts union ultra cc tails in
set_option maxHeartbeats 1500000 in
theorem gh_prefix_actual_vote :
    ∃ D H X U f L, GhPointwiseChart Z w R θ κ D H ∧ GhActualVote (M := M) w R κ H A X U f ∧
      M.IsSetInjectionFromTo J L κ X ∧ M.IsSetSurjectiveOnto J L κ X ∧
      Ed_push_d (M := M) κ X V L U ∧
      ∀ i d Y, Rd_entry_d i d L → GhIndexUnion (M := M) R W i Y → GhWordSlice (M := M) R H f d Y := by
  obtain ⟨_,kt,_⟩ := gh_exit_package Z real ad dc th ok small bad
  obtain ⟨D,T,chart⟩ := gh_exit_pointwise Z real ad dc th ok small bad
    (P := κ) (ZF.exists_inclusionInjection Z J (fun _ h => h))
  obtain ⟨G,pref⟩ := gh_union_prefixes Z κ R W
  have votes := gh_union_is_vote ok union ultra tails pref
  obtain ⟨H,X,U,f,L,ch,vote,h,onto,push,slices⟩ :=
    gh_ordinal_to_actual Z real ad dc th ultra cc
      (fun i => gh_pc_union_prefixes Z real ok small parts pref (i := i)) kt chart votes
  refine ⟨D,H,X,U,f,L,ch,vote,h,onto,push,?_⟩
  intro i d Y id yl
  apply slices i d Y id
  intro x
  have ik := h.1.input_mem_of_pairMember id
  exact (yl x).trans (and_congr_right fun xr =>
    ((pref i x).trans ((and_iff_right ik).trans (and_iff_right xr))).symm)

/-- All words are exact prefixes. The prefixes strictly beyond each fixed
index comprise a measure-one set. -/
def GhPrefixSlices (R κ W X U H f : M.Domain) : Prop :=
  (∀ d, M.mem d X → ∃ j, M.mem j κ ∧
    ∀ Y, GhIndexUnion (M := M) R W j Y → GhWordSlice (M := M) R H f d Y) ∧
  ∀ i, M.mem i κ → ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
    ∃ j, M.mem j κ ∧ M.mem i j ∧
      ∀ Y, GhIndexUnion (M := M) R W j Y → GhWordSlice (M := M) R H f d Y

include real ad dc th ok small bad parts union in
theorem gh_martin_union_vote :
    ∃ D H X U f, GhPointwiseChart Z w R θ κ D H ∧ GhActualVote (M := M) w R κ H A X U f ∧
      Ed_nonprincipal_d (M := M) U ∧ GhPrefixSlices (M := M) R κ W X U H f := by
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨V,ul,complete,_,high⟩ := gh_martin_at_exit Z real ad dc th ok small bad wk
  obtain ⟨D,H,X,U,f,L,chart,vote,h,onto,push,law⟩ :=
    gh_prefix_actual_vote Z real ad dc th ok small bad parts union ul complete high
  refine ⟨D,H,X,U,f,chart,vote,?_,?_,?_⟩
  · intro d B sing bu
    obtain ⟨_,C,cv,c⟩ := (push B).mp bu
    obtain ⟨i,ic⟩ := ul.2.1 C cv
    obtain ⟨ik,b,bb,ib⟩ := (c i).mp ic
    obtain ⟨Y,yv,above⟩ := high i ik
    obtain ⟨T,tv,tc,ty⟩ := ul.1.2.2.2 C Y cv yv
    obtain ⟨j,jt⟩ := ul.2.1 T tv
    obtain ⟨_,a,ab,ja⟩ := (c j).mp (tc j jt)
    obtain rfl := (sing b).mp bb
    obtain rfl := (sing a).mp ab
    have ij := h.2 _ _ _ ib ja
    exact KP.mem_irrefl_d K j (ij ▸ above j (ty j jt))
  · intro d dx
    obtain ⟨j,jk,jd⟩ := onto d dx
    exact ⟨j,jk,fun Y => law j d Y jd⟩
  intro i ik
  obtain ⟨C,cv,above⟩ := high i ik
  obtainₛ B,b := ⟪d ∈ X | ∃ j ∈ C, rd_entry0_sat_l(j,d,L)⟫
  obtain ⟨T,law'⟩ := ed_pull_l Z κ L B
  refine ⟨B,(push B).mpr ⟨fun d h => ((b d).mp h).1,T,
    ul.1.2.2.1 C T cv ?_ (fun j jt => ((law' j).mp jt).1),law'⟩,?_⟩
  · intro j jc
    have jk := ul.1.1 C cv j jc
    obtain ⟨d,dx,jd⟩ := h.1.2.2 j jk
    exact (law' j).mpr ⟨jk,d,(b d).mpr ⟨dx,j,jc,jd⟩,jd⟩
  intro d db
  obtain ⟨_,j,jc,jd⟩ := (b d).mp db
  exact ⟨j,ul.1.1 C cv j jc,above j jc,fun Y => law j d Y jd⟩

#print axioms gh_prefix_actual_vote
#print axioms gh_martin_union_vote
end UltimateL.Intro.RankMarker
