import UltimateL_WoodinGHUnionWadgeTheta
import UltimateL_WoodinCodedCut
import YesMetaZFC.SetTheory.Ord.SubsetRank
/-! Footnote 15, choice-free part: a wellordered *list* of distinct
continuous preimages of a fixed B has order type below the inner Theta.
The code takes its least indicated ordinal entry; no choice of reductions
for the whole list is made. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SharpSliceLabel / sharpSliceLabel_m (R P B F S e c j) in M using I,Z.1 :=
  ⟪∃ i ∈ S, ∃ A, rd_entry0_sat_l(i,A,F) ∧ GhUnionRow(R,P,B,c,A) ∧ rd_entry0_sat_l(i,j,e)⟫

set_option maxHeartbeats 3000000 in
theorem wellordered_wadge_slice {w R θ κ B Q F S : M.Domain}
    (real : Baire_d I w R) (th : Theta I R θ) (ok : M.IsOrdinal κ)
    (sK : M.MemberSubset S κ) (fn : M.IsSetFunctionFromTo I F κ Q)
    (pow : M.IsPowerSetOf Q R) (first : ∀ i, M.mem i S → ∀ j, M.mem j S → ∀ A,
      Rd_entry_d i A F → Rd_entry_d j A F → i=j)
    (less : ∀ i, M.mem i S → ∀ A, Rd_entry_d i A F → Reduces (M:=M) w R A B) :
    ∃ τ e, M.mem τ θ ∧ Or_subset_rank_d I S τ e := by
  obtain ⟨τ,e,ot⟩ := or_subset_rank_l I Z ok sK
  by_cases nonempty : ∃ i, M.mem i S
  · obtain ⟨i₀,ii⟩ := nonempty
    obtain ⟨j₀,jt0,_⟩ := ot.2.1.1.1.2.2 i₀ ii
    obtain ⟨P,resp⟩ := gh_responses Z real
    have uniq c u v (x : SharpSliceLabel (M:=M) R P B F S e c u)
        (y : SharpSliceLabel (M:=M) R P B F S e c v) : u=v := by
      obtain ⟨i,is,A,ia,ra,iu⟩ := x
      obtain ⟨j,js,A',ja,rb,jv⟩ := y
      obtain rfl := Z.1.eq_of_same_members A A' (fun r => (ra r).trans (rb r).symm)
      obtain rfl := first i is j js A ia ja
      exact ot.2.1.1.1.1.2 i u v iu jv
    obtainₛ (point) g,gf,read := ⟪c ∈ R ↦ a ∈ τ |
      SharpSliceLabel(R,P,B,F,S,e,c,a) ∨
      (a = j₀ ∧ ¬(∃ v, SharpSliceLabel(R,P,B,F,S,e,c,v)))⟫ using I
    case value =>
      intro c _
      by_cases yes : ∃ v, SharpSliceLabel (M:=M) R P B F S e c v
      · obtain ⟨v,hv⟩ := yes
        have jt : M.mem v τ := by
          obtain ⟨i,_,_,_,_,iv⟩ := hv
          exact ot.2.1.1.1.output_mem_of_pairMember iv
        exact ⟨v,jt,.inl hv,fun a ha =>
          ha.elim (uniq c v a hv) (fun no => (no.2 ⟨v,hv⟩).elim)⟩
      · exact ⟨j₀,jt0,.inr ⟨rfl,yes⟩,fun a ha => ha.elim (fun h => (yes ⟨a,h⟩).elim) (fun h => h.1.symm)⟩
    apply Exists.intro τ
    refine ⟨e,surjection_below_theta Z th ot.1 gf ?_,ot⟩
    intro j jt
    obtain ⟨i,si,ij⟩ := ot.2.1.2 j jt
    obtain ⟨A,aq,ia⟩ := fn.2.2 i (sK i si)
    obtain ⟨f,con,law⟩ := less i si A ia
    obtain ⟨c,cr,rd⟩ := resp f con
    refine ⟨c,cr,(read c j).mpr ⟨cr,.inl ⟨i,si,A,ia,?_,ij⟩⟩⟩
    intro x
    constructor
    · intro xa
      have xr := (pow A).mp aq x xa
      obtain ⟨y,yr,xy⟩ := (fn0_function_l K con.1).2.2 x xr
      exact ⟨xr,y,yr,(rd x y xr yr).mpr xy,(law x xr y yr xy).mp xa⟩
    · rintro ⟨xr,y,yr,cy,yb⟩
      exact (law x xr y yr ((rd x y xr yr).mp cy)).mpr yb
  · refine ⟨τ,e,?_,ot⟩
    obtain ⟨o,oe,ow⟩ := real.1.1.1
    have eq : τ=o := Z.1.eq_of_same_members _ _ (fun x =>
      ⟨fun xt => (nonempty ((ot.2.1.2 x xt).imp (fun _ h => h.1))).elim,
        fun xo => (oe x xo).elim⟩)
    rw [eq]
    obtain ⟨a,at'⟩ := th.2.1.1
    rcases KP.ordinal_trichotomy_l K ((real.1.isOrdinal K).mem ow) (th.1.mem at') with e|oa|ao
    · exact e ▸ at'
    · exact th.1.transitive a at' o oa
    · exact (oe a ao).elim

#print axioms wellordered_wadge_slice
end UltimateL.Intro.RankMarker.SteelCaseTwo
