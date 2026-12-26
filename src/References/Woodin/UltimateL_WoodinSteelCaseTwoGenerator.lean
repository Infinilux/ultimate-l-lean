import UltimateL_WoodinSteelProperGenerator
/-! The properly higher generator D from Steel 6.4 dominates every real set of
L(C,R), not only C. Comparisons on the initial segment and the one-generator
model L(D,R) suffice; determinacy for arbitrary real sets in the ambient
forcing extension is not assumed. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {C H R S T E : M.Domain} (s : Seed (M:=M) C R S) (t : Seed (M:=M) H R T)
local_alias "N" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "r" => s.real Z

include s in
private theorem strict_above {w D A : M.Domain} (real : Baire_d I w R)
    (dr : M.MemberSubset D R) (out : ¬ La_d S D) (ins : La_d S A)
    (cmp : ∀ B, Cm_d R D B → Reduces (M:=M) w R A D ∨ Reduces (M:=M) w R B A) :
    WadgeStrict w R A D := by
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨U,u⟩ := seed_exists Z A R
  have n (signed : GhSignedReducible Z R F D A) := out (gh_real_seed_monotone_param Z s ins u
    (gh_real_set_in_seed_of_signed Z real finite u dr signed))
  have bad := fun red => n ((gh_signed_iff_either_reduces Z real finite dr).mpr red)
  obtain ⟨D',cd⟩ := cm_exists_l (ZF.modelsKP Z) R D
  refine ⟨(cmp D' cd).resolve_right ?_,fun da => bad (.inl da)⟩
  rintro ⟨f,map,law⟩
  apply bad
  refine .inr ⟨f,map,fun x xr y yr xy => ?_⟩
  have cn := ((cd x).trans (and_iff_right xr)).symm.trans (law x xr y yr xy)
  exact Classical.not_not.symm.trans (not_congr cn)

private theorem single_seed_alternative {w A B D : M.Domain} (real : Baire_d I w R)
    (semi : ∀ (v : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v r → UnaryWadgeSemilinearity v r)
    (an : La_d S A) (bn : La_d S B) (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (cd : Cm_d R B D) : Reduces (M:=M) w R A B ∨ Reduces (M:=M) w R D A := by
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩
  obtain ⟨v,hv⟩ := UltimateL.Intro.Wadge.reflect_reals Z W (la_inner_l Z s.transitive) (r:=r) real
  have ew : w = i.map v := real.1.eq_l Z.1 (image_omega_kp_l i.map i.inj i.full W (ZF.modelsKP Z) hv.1)
  let a : N.Domain := ⟨A,an⟩
  let b : N.Domain := ⟨B,bn⟩
  obtain ⟨b',cb⟩ := cm_exists_l (ZF.modelsKP W) r b
  have comp : Cm_d R B (i.map b') := by
    intro y
    constructor
    · intro h
      obtain ⟨z,zb,rfl⟩ := (i.full b' y).mp h
      obtain ⟨zr,za⟩ := (cb z).mp zb
      exact ⟨i.mem.mpr zr,fun q => za (i.mem.mp q)⟩
    · rintro ⟨yr,ya⟩
      obtain ⟨z,zr,rfl⟩ := (i.full r y).mp yr
      exact i.mem.mpr ((cb z).mpr ⟨zr,fun q => ya (i.mem.mpr q)⟩)
  have eq := cm_unique_l Z.1 comp cd
  rcases semi v hv b a b' ((image_subset_iff_l i.map i.inj i.full).mp br)
      ((image_subset_iff_l i.map i.inj i.full).mp ar) cb with pos|neg
  · exact .inl (ew ▸ reduces_image_on_all_reals W Z i hv pos)
  · exact .inr (ew ▸ eq ▸ reduces_image_on_all_reals W Z i hv neg)

include t in
set_option maxHeartbeats 3000000 in
theorem higher_generator {w : M.Domain} (real : Baire_d I w R)
    (hr : ∀ B, M.mem B H → M.MemberSubset B R) (ch : M.mem C H)
    (closed : ∀ a b, M.mem a H → Cm_d R a b → M.mem b H)
    (pre : ∀ a b, M.MemberSubset a R → M.mem b H → Reduces (M:=M) w R a b → M.mem a H)
    (homAlt : ∀ a b, M.mem a H → M.mem b H → ∀ d, Cm_d R b d →
      Reduces (M:=M) w R a b ∨ Reduces (M:=M) w R d a)
    (ranking : ∀ (v : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v r →
      UnaryWadgeSemilinearity v r ∧ ∃ P α G : N.Domain, RankedWadge v r P α G)
    (singleAD : ∀ D, M.mem D H → ∀ U (u : Seed (M:=M) D R U), AD_d
      (kp_pair_l (ZF.modelsKP (la_model_zf_l U Z u.transitive))))
    (global : La_d T E) (missing : ¬ La_d S E) :
    ∃ D U, M.mem D H ∧ Seed (M:=M) D R U ∧ ¬ La_d S D ∧ La_d U C ∧
      ∀ A, La_d S A → M.MemberSubset A R → WadgeStrict w R A D := by
  obtain ⟨D,dh,out⟩ := outside_single_seed Z s t real hr closed pre ranking global missing
  have initial := strict_above Z s real (hr _ dh) out (s.contains_left Z) (homAlt _ _ ch dh)
  obtain ⟨U,u⟩ := seed_exists Z D R
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  have cu := gh_real_set_in_seed_of_signed Z real finite u (hr _ ch)
    ((gh_signed_iff_either_reduces Z real finite (hr _ ch)).mpr (.inl initial.1))
  refine ⟨D,U,dh,u,out,cu,?_⟩
  intro A aS ar
  apply strict_above Z s real (hr _ dh) out aS
  intro B cb
  apply single_seed_alternative Z u real _ (gh_real_seed_monotone_param Z u cu s aS)
    (u.contains_left Z) ar (hr _ dh) cb
  intro v hv
  exact unary_wadge_semilinearity_of_ad (la_model_zf_l U Z u.transitive) hv (singleAD D dh U u)

#print axioms higher_generator
end UltimateL.Intro.RankMarker.SteelCaseTwo
