import UltimateL_WoodinGHExitVote
import UltimateL_WoodinGHLocalVote
import UltimateL_WoodinGHVoteAttachSlices

/-! Encode an ordinal-indexed family on the one-letter words. No witnesses for the separate columns are chosen as a sequence. -/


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

include Z in
theorem gh_one_letter_map (hw : M.IsOmega w) (κ : M.Domain) :
    ∃ n X L, M.mem n w ∧ Rq_words_d n κ X ∧ M.IsSetInjectionFromTo J L κ X ∧
      M.IsSetSurjectiveOnto J L κ X := by
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨n,s,nw⟩ := hw.1.2 o ow
  obtain ⟨X,xs⟩ := ZF.exists_functionSpace Z J n κ
  obtainₛ (point) L,lf,read := ⟪i ∈ κ ↦ d ∈ X | Formula.satisfies_isFunctionFromTo_iff(d,n,κ) ∧
    ∀ j ∈ n, rd_entry0_sat_l(j,i,d)⟫ using J
  case value =>
    intro i ik
    obtain ⟨d,df,law⟩ := ZF.exists_constantFunction Z J (source := n) ik
    refine ⟨d,(xs d).mpr df,⟨df,fun j h => (law j i).mpr ⟨h,rfl⟩⟩,?_⟩
    intro t ht
    exact (fn0_of_function_l K df).ext_l Z.1 (fn0_of_function_l K ht.1)
      fun j h => ⟨i,(law j i).mpr ⟨h,rfl⟩,ht.2 j h⟩
  refine ⟨n,X,L,nw,(rq_words_l Z).mpr xs,⟨lf,?_⟩,?_⟩
  · intro i j d id jd
    have a := ((read i d).mp id).2
    exact a.1.1.2 o i j (a.2 o s.predecessor_mem) (((read j d).mp jd).2.2 o s.predecessor_mem)
  intro d dx
  have df := (xs d).mp dx
  obtain ⟨i,ik,oi⟩ := df.2.2 o s.predecessor_mem
  refine ⟨i,ik,(read i d).mpr ⟨ik,df,?_⟩⟩
  intro j jn
  have eq := Z.1.eq_of_same_members _ _ (((s j).mp jn).resolve_left (empty j))
  exact eq.symm ▸ oi

include real ad dc th inj cols in
theorem gh_pc_letter_row (d : M.Domain) :
    GhPointclass Z w R θ (fun x => ∃ i, Rd_entry_d i d L ∧ Rd_entry_d i x G) := by
  by_cases h : ∃ i, Rd_entry_d i d L
  · obtain ⟨i,id⟩ := h
    apply gh_pc_congr Z (cols i (inj.1.input_mem_of_pairMember id))
    intro x _
    refine ⟨fun ix => ⟨i,id,ix⟩,?_⟩
    rintro ⟨j,jd,jx⟩
    obtain rfl := inj.2 _ _ _ id jd
    exact jx
  obtain ⟨z,empty,_⟩ := real.1.1.1
  exact ⟨z,gh_presented_empty Z real ad dc th empty,
    fun x _ => iff_of_false (empty x) (fun ⟨i,id,_⟩ => h ⟨i,id⟩)⟩

include real ad dc th inj cols in
theorem gh_attach_ordinal_rows (chart : GhPointwiseChart Z w R θ κ D T)
    (xd : M.MemberSubset X D) :
    ∃ H f, GhPointwiseChart Z w R θ κ D H ∧ Map (M := M) w R f ∧
      ∀ x y, M.mem x R → Rd_entry_d x y f → ∀ i d, Rd_entry_d i d L →
        (GhContainsWord (M := M) H d y ↔ Rd_entry_d i x G) := by
  obtainₛ B,un := ⟪D ∪ R⟫
  obtainₛ W,_rel,read := ⟪d,x ∈ B | ∃ i, rd_entry0_sat_l(i,d,L) ∧ rd_entry0_sat_l(i,x,G)⟫ using J
  have rows d (dd : M.mem d D) : GhPointclass Z w R θ (fun x => Rd_entry_d d x W) := by
    apply gh_pc_congr Z (gh_pc_letter_row Z real ad dc th inj cols d)
    intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    exact ⟨fun h => (read _ _).mpr ⟨(un d).mpr (.inl dd),(un x).mpr (.inr xr),h⟩,
      fun h => ((read _ _).mp h).2.2⟩
  obtain ⟨H,f,ch,map,law⟩ := gh_attach_slices Z real ad dc th chart rows
  refine ⟨H,f,ch,map,?_⟩
  intro x y xr xy i d id
  have dd := xd d (inj.1.output_mem_of_pairMember id)
  refine (law x y xr xy d dd).trans ⟨?_,fun ix => (read _ _).mpr
    ⟨(un d).mpr (.inl dd),(un x).mpr (.inr xr),i,id,ix⟩⟩
  intro dx
  obtain ⟨_,_,j,jd,jx⟩ := (read d x).mp dx
  obtain rfl := inj.2 _ _ _ id jd
  exact jx

#print axioms gh_one_letter_map
#print axioms gh_pc_letter_row
#print axioms gh_attach_ordinal_rows
end UltimateL.Intro.RankMarker
