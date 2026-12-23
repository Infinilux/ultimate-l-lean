import UltimateL_WoodinGHDecoderWidth
import UltimateL_WoodinGHCountableTreePositive
import YesMetaZFC.SetTheory.Card.OrdinalCardinality

/-! Same-reals descent of both actual projective-witness trees from a model of AD.
The bound is the receiving model's Theta, not that of the outer AD model.
No small-model tree, old witness set or homogeneous representation is an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem wordBound {w α Q F : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (wa : M.MemberSubset w α) (q : M.IsCartesianProduct J Q w α) (f : Fseq_space_d J w Q F) :
    M.CardinalLessOrEqual J F α := by
  obtain ⟨μ,⟨cm,b⟩,_⟩ := ZF.ordinalCardinal_existsUnique Z J oa
  obtain ⟨a,ab⟩ := b
  obtain ⟨s,si⟩ := ZF.exists_inverseBijection Z J ab
  obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection Z J wa
  have wm := ZF.exists_compositionInjection Z J inj si.1
  have inf : M.IsInfiniteCardinal J w μ := ⟨cm,wm⟩
  obtain ⟨c,cf⟩ := ZF.fseq_bound_l J Z hw inf (ZF.infinite_product_l J Z hw inf wm ⟨s,si.1⟩ q) f
  exact ZF.exists_compositionInjection Z J cf ab.1

variable {R A S : M.Domain} (t : Seed (M:=M) A R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z t.transitive
local_alias "I" => kp_pair_l (ZF.modelsKP W)

private theorem natReal {w : L.Domain} (real : Baire_d J w.val R) : Baire_d I w (t.real Z) := by
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=t.real Z) real
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  have eq : v = w := Subtype.ext ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1)
  exact eq ▸ hv

/- The finite-node universes, tree codes and the complete projection relation
are pulled back literally. Even a non-cardinal (or finite) ordinal alphabet works. -/
set_option maxHeartbeats 1800000 in
theorem gh_local_ordinal_tree_descent {w α θ : L.Domain} {Q F T : M.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ)
    (small : L.mem α θ) (prod : M.IsCartesianProduct J Q w.val α.val)
    (fs : Fseq_space_d J w.val Q F) (tree : Tree_d (M:=M) F T) :
    ∃ q f u : L.Domain, q.val = Q ∧ f.val = F ∧ u.val = T ∧
      L.IsCartesianProduct I q w α ∧ Fseq_space_d I w q f ∧ Tree_d (M:=L) f u ∧
      ∀ x : L.Domain, Tp_projection_d I w w q f u x ↔ Tp_projection_d J w.val w.val Q F T x.val := by
  let k := ZF.modelsKP W
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  have hv := natReal Z t real
  have oa := th.1.mem small
  have oa' := (KP.kp_ord_image_l k K e.map e.inj e.full).mp oa
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W I w α
  have hq' : M.IsCartesianProduct J (e.map q) w.val α.val := image_product_l e.map e.inj e.full hq
  obtain rfl : Q = e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l I W hv.1 q
  have hf' := image_fseq_l W Z e.map e.inj e.full hv.1 real.1 hf
  obtain rfl : F = e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hf' i).symm
  have cap : SubsetCover e f := by
    rcases KP.ordinal_trichotomy_l k (hv.1.isOrdinal k) oa with eq | lt | gt
    · obtain rfl := eq
      obtain ⟨id,hi,_⟩ := ZF.exists_identityBijection W I w
      have inf : L.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I W hv.1,id,hi⟩
      apply subsetCover_small W Z e (μ:=w) _ (ZF.fseq_bound_l I W hv.1 inf
        (ZF.infinite_product_l I W hv.1 inf inf.2 inf.2 hq) hf)
      apply subsetCover_of_sequence_closure W Z e hv.1
      intro a af
      obtain ⟨b,_,eq⟩ := (e.full (t.real Z) a).mp ((real.2 a).mpr (fn0_function_l K af))
      exact ⟨b,eq⟩
    · obtain ⟨z,_,zw⟩ := hv.1.1.1
      obtain ⟨G,gn,fn,onto⟩ := (gh_seed_norm_at_iff_internal_theta Z t oa' ⟨z.val,oa.transitive.memberSubset lt z zw⟩ th).mpr small
      obtain ⟨P,pow,ps⟩ := gh_relative_power_ad Z real ad t.transitive (t.contains_right Z) gn oa' fn.1.2 onto
      apply subsetCover_small W Z e (μ:=α) _ (wordBound W hv.1 oa (oa.transitive.memberSubset lt) hq hf)
      intro Y Yα
      exact ⟨⟨Y,la_transitive_l S (ZF.models_kpi_l Z) t.transitive ps ((pow Y).mpr Yα)⟩,rfl⟩
    · obtain ⟨id,hi,_⟩ := ZF.exists_identityBijection W I w
      have inf : L.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I W hv.1,id,hi⟩
      apply subsetCover_small W Z e (μ:=w) _ (ZF.fseq_bound_l I W hv.1 inf
        (ZF.infinite_product_l I W hv.1 inf inf.2 (ZF.exists_inclusionInjection W I ((hv.1.isOrdinal k).transitive.memberSubset gt)) hq) hf)
      apply subsetCover_of_sequence_closure W Z e hv.1
      intro a af
      obtain ⟨b,_,eq⟩ := (e.full (t.real Z) a).mp ((real.2 a).mpr (fn0_function_l K af))
      exact ⟨b,eq⟩
  obtain ⟨u,rfl⟩ := cap T tree.1
  have tr : Tree_d (M:=L) f u := ⟨fun s hs => e.mem.mp (tree.1 s.val hs),fun s su b bf bs =>
    e.mem.mp (tree.2 s.val su b.val bf ((image_subset_iff_l e.map e.inj e.full).mpr bs))⟩
  exact ⟨q,f,u,rfl,rfl,rfl,hq,hf,tr,fun _ => gh_ordinal_tree_projection_absolute W Z e hv.1 oa hq hf hf' tr⟩

set_option maxHeartbeats 1500000 in
theorem gh_local_suslin_descent {w α θ : L.Domain} {Y : M.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ)
    (small : L.mem α θ) (yr : M.MemberSubset Y R) (tree : GhOrdinaryProjection Z w.val α.val Y) :
    ∃ y : L.Domain, y.val = Y ∧ L.MemberSubset y (t.real Z) ∧ GhOrdinaryProjection W w α y := by
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  have hv := natReal Z t real
  obtain ⟨Q,F,T,prod,fs,tr,p⟩ := tree
  obtain ⟨q,f,u,eq,ef,et,hq,hf,hu,abs⟩ := gh_local_ordinal_tree_descent Z t real ad th small prod fs tr
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp (th.1.mem small)
  have ys := gh_named_ordinal_projection_in_seed Z real t oa prod fs tr (et ▸ u.property) yr
    (fun x xr => p x (fn0_of_function_l K ((real.2 x).mp xr)))
  refine ⟨⟨Y,ys⟩,rfl,fun z zy => yr z.val zy,q,f,u,hq,hf,hu,fun z zf => (abs z).trans (p z.val ?_)⟩
  exact fn0_of_function_l K ((real.2 z.val).mp ((hv.2 z).mpr (fn0_function_l (ZF.modelsKP W) zf)))

/- A *single* external solution and its complementary ordinary projections are
recovered downstairs together with truth of the identical real matrix. -/
set_option maxHeartbeats 1800000 in
theorem gh_local_scs_witness_for_matrix {w α β θ : L.Domain} {Y B : M.Domain} {n}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ)
    (a : L.mem α θ) (b : L.mem β θ) (yr : M.MemberSubset Y R) (neg : Cm_d R Y B)
    (yes : GhOrdinaryProjection Z w.val α.val Y) (no : GhOrdinaryProjection Z w.val β.val B)
    (p : Rt_form_m n) (v : Fin n → L.Domain)
    (hit : Rt_truth_d Y R p (fun i => (v i).val)) :
    ∃ y c : L.Domain, y.val = Y ∧ c.val = B ∧ L.MemberSubset y (t.real Z) ∧ Cm_d (t.real Z) y c ∧
      GhOrdinaryProjection W w α y ∧ GhOrdinaryProjection W w β c ∧ Rt_truth_d y (t.real Z) p v := by
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  obtain ⟨y,ey,small,py⟩ := gh_local_suslin_descent Z t real ad th a yr yes
  obtain ⟨c,ec,_,pc⟩ := gh_local_suslin_descent Z t real ad th b (fun x xb => ((neg x).mp xb).1) no
  refine ⟨y,c,ey,ec,small,fun x => ?_,py,pc,(rt_truth_of_full_real_set e p v).mpr ?_⟩
  · change M.mem x.val c.val ↔ M.mem x.val R ∧ ¬ M.mem x.val y.val
    rw [ey,ec]
    exact neg x.val
  · change Rt_truth_d y.val R p (fun i => (v i).val)
    exact ey ▸ hit

#print axioms gh_local_ordinal_tree_descent
#print axioms gh_local_suslin_descent
#print axioms gh_local_scs_witness_for_matrix
end UltimateL.Intro.RankMarker
