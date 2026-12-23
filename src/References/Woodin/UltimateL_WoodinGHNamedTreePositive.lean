import UltimateL_WoodinGHOrdinalTreeTrace
import UltimateL_WoodinGHSigmaRankSeed
import UltimateL_WoodinGHCanonicalTest

/-! The ordinary tree T can be uncountable and need not be OD, homogeneous
or equipped with measures. Only its membership in a good full-real seed
is required. An existential positive certificate recognized by T then
gives an actual UB witness in the ZFC cutoff. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
set_option maxHeartbeats 1000000 in
theorem gh_named_ordinal_projection_in_seed {R A S w α Q F T E : M.Domain}
    (real : Baire_d I w R) (t : Seed (M:=M) A R S) (ord : M.IsOrdinal α)
    (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F)
    (tree : Tree_d (M:=M) F T) (ts : La_d S T) (er : M.MemberSubset E R)
    (proj : ∀ x, M.mem x R → (Tp_projection_d I w w Q F T x ↔ M.mem x E)) :
    La_d S E := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  have eq := (image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1
  obtain rfl : w=e.map v := eq.symm
  let a : L.Domain := ⟨α,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive ord⟩
  have oa : L.IsOrdinal a := (KP.kp_ord_image_l k K e.map e.inj e.full).mpr ord
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W J v a
  have hq' : M.IsCartesianProduct I (e.map q) (e.map v) α := image_product_l e.map e.inj e.full hq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l J W hv.1 q
  have hf' := image_fseq_l W Z e.map e.inj e.full hv.1 real.1 hf
  obtain rfl : F=e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hf' i).symm
  let u : L.Domain := ⟨T,ts⟩
  have tr : Tree_d (M:=L) f u := by
    refine ⟨fun s hs => e.mem.mp (tree.1 s.val hs),?_⟩
    intro s su b bf bs
    exact e.mem.mp (tree.2 s.val su b.val bf ((image_subset_iff_l e.map e.inj e.full).mpr bs))
  obtain ⟨B,rd⟩ := tp_payoff_l W v v q f u r
  suffices eq : B.val=E from eq ▸ B.property
  apply Z.1.eq_of_same_members
  intro b
  constructor
  · intro bB
    obtain ⟨y,yB,rfl⟩ := (e.full B b).mp bB
    obtain ⟨yr,h⟩ := (rd y).mp yB
    exact (proj y.val yr).mp ((gh_ordinal_tree_projection_absolute W Z e hv.1 oa hq hf hf' tr).mp h)
  · intro be
    obtain ⟨y,yr,rfl⟩ := (e.full r b).mp (er b be)
    exact e.mem.mpr ((rd y).mpr ⟨yr,
      (gh_ordinal_tree_projection_absolute W Z e hv.1 oa hq hf hf' tr).mpr ((proj y.val yr).mpr be)⟩)

theorem gh_named_ordinal_tree_fixed (C : M.Models ZFC) {w R Γ x E A S α Q F T : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u)) (er : M.MemberSubset E R)
    (ag : M.mem A Γ) (t : Seed (M:=M) A R S) (op : M.IsOrdinal α)
    (prod : M.IsCartesianProduct (pairs C) Q w α) (fs : Fseq_space_d (pairs C) w Q F)
    (tree : Tree_d (M:=M) F T) (ts : La_d S T)
    (proj : ∀ y, M.mem y R → (Tp_projection_d (pairs C) w w Q F T y ↔ M.mem y E)) :
    GhFixedPass C w R x := by
  let W := ZFC.models_zf_l C
  apply gh_fixed_of_capture C real top trace xr
  exact (capture_iff_od W real xr).mpr ⟨A,S,ag,t,gh_sigma_singleton_in_seed W real t xr ord p uniq er yes
    (gh_named_ordinal_projection_in_seed W real t op prod fs tree ts er proj)⟩

#print axioms gh_named_ordinal_projection_in_seed
#print axioms gh_named_ordinal_tree_fixed
end UltimateL.Intro.RankMarker
