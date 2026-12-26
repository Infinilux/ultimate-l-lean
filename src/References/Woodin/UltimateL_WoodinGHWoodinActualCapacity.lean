import UltimateL_WoodinGHWoodinProductCapacity
import UltimateL_WoodinGHWoodinCapacityCountable
import UltimateL_WoodinGHWoodinWideCountable

/-! The capacity that absorption uses in H∞ is uniformly represented by
the very cardinals that the ambient universe can collapse over the bare
local intermediates. No extra nondegeneracy of the quotient algebras. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {I U F P w R S : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem actual_capacity_section (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (B : Section I F)
    (small : ∀ i : Index I, M.CardinalLessOrEqual J i.val w)
    (labels : ∀ i : Index I, GhWideTraceLabels Z w S (param params i) i.val (val B i)) :
    let H := model Z u.1 F
    let W := ZFC.models_zf_l (model_zfc Z params u)
    ∃ a d : Section I F, (∀ i : Index I, val a i=w) ∧
      H.IsOmega (germ u.1 a) ∧ GhWideCapacity W (germ u.1 a) (germ u.1 B) (germ u.1 d) ∧
      H.IsUncountableCardinal (kp_pair_l (ZF.modelsKP W)) (germ u.1 a) (germ u.1 d) ∧
      ∀ i : Index I, GhWideCapacity (hb_model_zf_l Z (param params i))
        (atRow Z params i a) (atRow Z params i B) (atRow Z params i d) ∧
        M.CardinalLessOrEqual J (val d i) w ∧ ∀ (N : Structure.{0}) (C : N.Models ZFC) (e : FullMap N M)
        (k : N.Domain), e.map k=val d i → ∃ (v D O : N.Domain) (G : M.Domain),
          N.IsOmega v ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) v k D ∧
          Cond_order_d N D O D ∧ (∀ b c, Entry_d N b c O ↔ N.mem b D ∧ N.mem c D ∧ N.MemberSubset c b) ∧
          M.MemberSubset G (e.map D) ∧ Generic_d N D O D (fun q => M.mem (e.map q) G) := by
  obtain ⟨a,wr⟩ := constant_ordinal (I:=I) (F:=F) Z (real.1.isOrdinal K)
  obtain ⟨d,row,cap⟩ := capacity_section Z real.1 params u a B wr
  have wH := native_omega Z real.1 params u a wr
  refine ⟨a,d,wr,wH,cap,(gh_wide_capacity_above _ wH cap).1,fun i => ?_⟩
  let e := rowMap Z (param params i)
  have eq : e.map (atRow Z params i a)=w := wr i
  have count : M.CardinalLessOrEqual J (val d i) w := by
    have bound := gh_wide_capacity_countable Z (hb_model_zf_l Z (param params i)) e
      (by rw [eq]; exact real) ad (by rw [eq]; exact dc)
      (by rw [eq]; exact gh_wide_local_countable Z real ad dc (small i) (labels i)) (row i)
    exact eq ▸ bound
  exact ⟨row i,count,fun N C e k eq => gh_woodin_full_collapse_generic Z C e k real ad dc (eq.symm ▸ count)⟩

#print axioms actual_capacity_section
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
