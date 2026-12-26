import UltimateL_WoodinGHNormRawExists
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


/-- The main degree test applies the compiled *same intrinsic family*
to every signed pullback, not just to packets already named in H. -/
noncomputable def ghNormRawMainMinimum {k} (eval : Rt_form_m 4) (a : Fin 3→Fin k)
    (p q : Fin k) (u : Fin 7→Fin k) : Rt_form_m k :=
  ghNormMainCheck (ghNormRawExists eval a p q u) (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u)

theorem gh_norm_raw_main_minimum_exact {k} {b : Basis M} {R f g H A C I : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hr : M.MemberSubset H R) (arith : GhNormArithmeticDiagram Z b b.w R f g C A I)
    (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k) (u : Fin 7→Fin k)
    (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) I) :
    let legal := GhNormActualRaw Z eval b.w R b.T (v (a 0)) f g
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormRawMainMinimum eval a p q u) v ↔
      ∀ r Y B β t, GhNormConeReal Z (b:=b) R H r Y →
        GhNormEligible Z R b.T legal Y B β t → GhSignedReducible Z R b.T H Y := by
  dsimp only
  have parser := gh_norm_concrete_cone_template Z arith bs.reals idx p q u v vf vg vr names
  refine (gh_norm_main_check_exact Z bs idx parser hr vr (ghNormRawExists eval a p q u)).trans ?_
  have exactRaw {Y : M.Domain} (yr : M.MemberSubset Y R) :=
    gh_norm_raw_exists_exact Z bs dc idx ad yr arith eval a p q u v vf vg vr slots names
  constructor
  · intro m r Y B β t cone eligible
    obtain ⟨raw,P,S,D,fm⟩ := eligible
    exact m Y ((exactRaw fm.mainSubset).mpr ⟨B,β,t,raw⟩) (gh_norm_cone_real_sound Z cone)
  · intro m Y parsed red
    obtain ⟨r,cone⟩ := gh_read_cone Z bs red
    obtain ⟨c,cell⟩ := gh_norm_signed_code_cell_complete Z bs idx red
    obtain ⟨B,β,t,raw⟩ := (exactRaw (gh_norm_signed_cell_subset cell)).mp parsed
    obtain ⟨_,P,S,D,_,_,_,fm,_⟩ := show GhNormActualRaw Z eval b.w R b.T (v (a 0)) f g Y B β t from raw
    exact m r Y B β t cone ⟨raw,P,S,D,fm.1,fm.2.1,fm.2.2.1,fm.2.2.2.1,fm.2.2.2.2.1,
      fm.2.2.2.2.2.1,fm.2.2.2.2.2.2.1,fm.2.2.2.2.2.2.2⟩

#print axioms gh_norm_raw_main_minimum_exact
end UltimateL.Intro.RankMarker