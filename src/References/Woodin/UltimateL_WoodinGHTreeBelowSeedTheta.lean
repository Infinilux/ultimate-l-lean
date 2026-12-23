import UltimateL_WoodinGHActualTreeRoot
import UltimateL_WoodinGHCodedTransfer

/-! Below a single seed's real-surjection bound, AD puts **all** ordinary
trees on the given infinite cardinal in that seed, not just the trees whose
successive initial restrictions happen to belong to it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1400000 in
theorem gh_all_tree_codes_below_seed_norm {w R B S κ Q N T H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (t : Seed (M:=M) B R S)
    (card : M.IsInfiniteCardinal J w κ) (named : La_d S H)
    (norm : M.IsSetFunctionFromTo J H R κ) (onto : M.IsSetSurjectiveOnto J H R κ)
    (prod : M.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q N)
    (sub : M.MemberSubset T N) : La_d S T := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1).symm
  let a : L.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive card.1.1⟩
  have ca : L.IsCardinal I a := KP.kp_cardinal_reflect_l k K e.map e.inj e.full card.1
  have vs : M.MemberSubset (e.map v) κ := by
    rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) card.1.1 with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact card.1.1.transitive.memberSubset lt
    · exact False.elim ((ZF.omega_cardinal_l J Z real.1).2 κ gt
        (ZF.equinumerous_of_cardinalLessOrEqual Z J
          (ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset gt)) card.2))
  have inf : L.IsInfiniteCardinal I v a :=
    ⟨ca,ZF.exists_inclusionInjection W I (fun i iv => vs i.val iv)⟩
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W I v a
  have hq' : M.IsCartesianProduct J (e.map q) (e.map v) κ := image_product_l e.map e.inj e.full hq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l I W hv.1 q
  have hf' := image_fseq_l W Z e.map e.inj e.full hv.1 real.1 hf
  obtain rfl : N=e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hf' i).symm
  obtain ⟨id,ii,_⟩ := ZF.exists_identityBijection W I a
  obtain ⟨h,small⟩ := ZF.fseq_bound_l I W hv.1 inf (ZF.infinite_product_l I W hv.1 inf inf.2 ⟨id,ii⟩ hq) hf
  let n : L.Domain := ⟨H,named⟩
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e (w:=v) (R:=r) (F:=n) (θ:=a)
    real ad card.1.1 norm.1.2 onto small
  obtain ⟨b,_,eq⟩ := (e.full P T).mp ((pow T).mpr sub)
  exact eq ▸ b.property

theorem gh_actual_tree_below_seed_norm_original_root {w R θ B S E x f g κ Q F T H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (xr : M.mem x R) (idx : Kc_index_d J w f g) (er : M.MemberSubset E R)
    (card : M.IsInfiniteCardinal J w κ) (named : La_d S H)
    (norm : M.IsSetFunctionFromTo J H R κ) (onto : M.IsSetSurjectiveOnto J H R κ)
    (prod : M.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q F)
    (tree : Tree_d (M:=M) F T)
    (proj : ∀ y, M.mem y R → (Tp_projection_d J w w Q F T y ↔ M.mem y E))
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    GhNamedOriginalRoot Z R θ S x φ :=
  gh_actual_named_tree_original_root Z real dc th br t xr idx er card.1.1 prod fs tree
    (gh_all_tree_codes_below_seed_norm Z real ad t card named norm onto prod fs tree.1) proj φ cl yes

#print axioms gh_all_tree_codes_below_seed_norm
#print axioms gh_actual_tree_below_seed_norm_original_root
end UltimateL.Intro.RankMarker
