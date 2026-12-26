import UltimateL_WoodinGHNamedTreePositive
import UltimateL_WoodinGHVoteChartedBoundary
import UltimateL_SteelForcingLift
import UltimateL_WoodinSmallForcingClosure

/-! Countable alphabets require **no internal-tree premise**. Recode a
countable alphabet in the ambient universe; all ordinary trees on ω×ω
are real-coded, hence already in every seed containing all reals. For
a positive witness either the witness or its complement may be Suslin. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem gh_omega_tree_captured_as_set {A S R w Q F T : M.Domain}
    (real : Baire_d I w R) (t : Seed (M:=M) A R S)
    (prod : M.IsCartesianProduct I Q w w) (fs : Fseq_space_d I w Q F) (tree : M.MemberSubset T F) :
    La_d S T := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1).symm
  have covered : SubsetCover e v := subsetCover_of_sequence_closure W Z e hv.1 fun a fn => by
    obtain ⟨b,_,eq⟩ := (e.full r a).mp ((real.2 a).mpr (fn0_function_l K fn))
    exact ⟨b,eq⟩
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W J v v
  have hq' : M.IsCartesianProduct I (e.map q) (e.map v) (e.map v) := image_product_l e.map e.inj e.full hq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l J W hv.1 q
  have hf' := image_fseq_l W Z e.map e.inj e.full hv.1 real.1 hf
  obtain rfl : F=e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hf' i).symm
  obtain ⟨idv,hi,_⟩ := ZF.exists_identityBijection W J v
  have inf : L.IsInfiniteCardinal J v v := ⟨ZF.omega_cardinal_l J W hv.1,idv,hi⟩
  have small := ZF.fseq_bound_l J W hv.1 inf (ZF.infinite_product_l J W hv.1 inf inf.2 inf.2 hq) hf
  obtain ⟨b,hb⟩ := subsetCover_small W Z e covered small T tree
  exact hb ▸ b.property

private theorem recodeAlphabet {w P κ E : M.Domain} (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual I P κ) (prj : GhOrdinaryProjection Z w P E) :
    GhOrdinaryProjection Z w κ E := by
  obtain ⟨e,inj⟩ := small
  obtain ⟨Q,H,T,pr,fs,tr,read⟩ := prj
  obtainₛ D,pair := ⟪w × κ⟫ using I
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z hw D
  obtain ⟨_,map⟩ := exists_coord_inj Z pr pair inj
  obtain ⟨U,tr',_,same⟩ := recode_tree_of_inj Z hw map fs gs tr
  exact ⟨D,G,U,pair,gs,tr',fun x xf => (same x).trans (read x xf)⟩

include Z in
theorem gh_countable_projection_in_seed {A S R w E P : M.Domain}
    (real : Baire_d I w R) (t : Seed (M:=M) A R S) (small : M.CardinalLessOrEqual I P w)
    (er : M.MemberSubset E R) (prj : GhOrdinaryProjection Z w P E) : La_d S E := by
  obtain ⟨Q,F,T,prod,fs,tree,read⟩ := recodeAlphabet Z real.1 small prj
  exact gh_named_ordinal_projection_in_seed Z real t (real.1.isOrdinal K) prod fs tree
    (gh_omega_tree_captured_as_set Z real t prod fs tree.1) er
    (fun y yr => read y (fn0_of_function_l K ((real.2 y).mp yr)))

include Z in
theorem gh_countable_signed_in_seed {A S R w E P : M.Domain}
    (real : Baire_d I w R) (t : Seed (M:=M) A R S) (small : M.CardinalLessOrEqual I P w)
    (er : M.MemberSubset E R) (sign : GhOrdinaryProjection Z w P E ∨
      ∃ B, Cm_d R E B ∧ GhOrdinaryProjection Z w P B) : La_d S E := by
  rcases sign with ordinary|⟨B,cm,ordinary⟩
  · exact gh_countable_projection_in_seed Z real t small er ordinary
  · let W := la_model_zf_l S Z t.transitive
    let J := kp_pair_l (ZF.modelsKP W)
    let b : (relativeModel Z S).Domain :=
      ⟨B,gh_countable_projection_in_seed Z real t small (fun y h => ((cm y).mp h).1) ordinary⟩
    let r := t.real Z
    obtainₛ f,rf := ⟪z ∈ r | ¬ z ∈ b⟫ using J
    let e : FullMap (relativeModel Z S) M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
    suffices eq : f.val=E from eq ▸ f.property
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zf
      obtain ⟨y,yf,rfl⟩ := (e.full f z).mp zf
      obtain ⟨yr,no⟩ := (rf y).mp yf
      exact Classical.byContradiction fun n => no ((cm y.val).mpr ⟨yr,n⟩)
    · intro ze
      obtain ⟨y,yr,rfl⟩ := (e.full r z).mp (er _ ze)
      exact e.mem.mpr ((rf y).mpr ⟨yr,fun h => ((cm y.val).mp h).2 ze⟩)

theorem gh_countable_signed_tree_fixed (C : M.Models ZFC) {w R Γ x E P : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u)) (er : M.MemberSubset E R)
    (small : M.CardinalLessOrEqual (pairs C) P w)
    (sign : GhOrdinaryProjection (ZFC.models_zf_l C) w P E ∨
      ∃ B, Cm_d R E B ∧ GhOrdinaryProjection (ZFC.models_zf_l C) w P B) :
    GhFixedPass C w R x := by
  let W := ZFC.models_zf_l C
  obtain ⟨S,t⟩ := seed_exists W R R
  apply gh_fixed_of_capture C real top trace xr
  exact (capture_iff_od W real xr).mpr ⟨R,S,(top R).mpr ⟨fun _ => id,real_ub W w R⟩,t,
    gh_sigma_singleton_in_seed W real t xr ord p uniq er yes
      (gh_countable_signed_in_seed W real t small er sign)⟩

#print axioms gh_omega_tree_captured_as_set
#print axioms gh_countable_signed_tree_fixed
end UltimateL.Intro.RankMarker
