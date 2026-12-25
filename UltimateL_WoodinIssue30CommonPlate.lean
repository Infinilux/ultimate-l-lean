import UltimateL_WoodinIssue30CommonNatural
/-!
# Issue 30: all nonordinal components of a node agree

An elementary map is not a full map. Recover the agreement first
for arbitrary subsets and binary relations on ω and then for
functions whose values are relations on ω. The parameter used for
induction is only the represented graph on naturals.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Sub / issue30Sub_m (w A) in M :=
  ⟪A ⊆ w⟫

set_predicate Issue30SmallRelation / issue30SmallRelation_m (w R) in M using I, Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    ∀ a b, entry_sat_l(a,b,R) → a ∈ w ∧ b ∈ w⟫

set_predicate Issue30SmallFamily / issue30SmallFamily_m (w A F) in M using Z, I, Z.1 :=
  ⟪Formula.satisfies_isFunction_iff(F) ∧ Formula.satisfies_isDomain_iff(A,F) ∧
    ∀ i f, entry_sat_l(i,f,F) → i ∈ w ∧ Issue30SmallRelation(w,f)⟫

variable {V N : Structure.{0}} (ZV : V.Models ZF) (ZN : N.Models ZF)
  (u : FullMap M N) (v : FullMap V N) {j : M.Domain → V.Domain} (el : Elementary j)
  {w : M.Domain} (hw : M.IsOmega w) (same : ∀ i, M.mem i w → u.map i = v.map (j i))
include Z ZV ZN hw el same

theorem issue30_common_subset {A : M.Domain} (sub : M.MemberSubset A w) :
    u.map A = v.map (j A) := by
  let ρ : Env M 2 := ⟨fun i => [w,A].get i,fun _ => w⟩
  have sub' : V.MemberSubset (j A) (j w) := by
    apply (issue30Sub_sat_l (image_env_l j ρ) (.bound 0) (.bound 1)).mp
    apply (el _ (issue30Sub_m_freeClosed _ _ rfl rfl) ρ).mp
    exact (issue30Sub_sat_l ρ (.bound 0) (.bound 1)).mpr sub
  apply ZN.1.eq_of_same_members
  intro t
  constructor
  · intro h
    obtain ⟨a,aa,rfl⟩ := (u.full _ _).mp h
    rw [same a (sub _ aa)]
    exact v.mem.mpr ((issue30_elem_mem el a A).mp aa)
  · intro h
    obtain ⟨a,aa,rfl⟩ := (v.full _ _).mp h
    have aw := v.mem.mpr (sub' a aa)
    rw [← issue30_common_omega Z ZV ZN u v el hw] at aw
    obtain ⟨b,bw,eq⟩ := (u.full w _).mp aw
    obtain rfl := v.inj ((same b bw).symm.trans eq)
    rw [← same b bw]
    exact u.mem.mpr ((issue30_elem_mem el b A).mpr aa)

theorem issue30_common_relation {R : M.Domain} (small : Issue30SmallRelation Z w R) :
    u.map R = v.map (j R) := by
  let ρ : Env M 2 := ⟨fun i => [w,R].get i,fun _ => w⟩
  have high : Issue30SmallRelation ZV (j w) (j R) := by
    apply (issue30SmallRelation_sat_l ZV (image_env_l j ρ) (.bound 0) (.bound 1)).mp
    apply (el _ (issue30SmallRelation_m_freeClosed _ _ rfl rfl) ρ).mp
    exact (issue30SmallRelation_sat_l Z ρ (.bound 0) (.bound 1)).mpr small
  have es := image_entry_iff_l u.map u.inj u.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have et := image_entry_iff_l v.map v.inj v.full (KP.exists_pair (ZF.modelsKP ZV)) ZN.1
  have down {a : V.Domain} (aw : V.mem a (j w)) : ∃ b, M.mem b w ∧ j b = a := by
    have here := v.mem.mpr aw
    rw [← issue30_common_omega Z ZV ZN u v el hw] at here
    obtain ⟨b,bw,eq⟩ := (u.full w _).mp here
    exact ⟨b,bw,v.inj ((same b bw).symm.trans eq)⟩
  apply Structure.IsSetRelation.eq_of_pairMember_iff ZN.1
    (issue30_relation_image Z ZN u small.1) (issue30_relation_image ZV ZN v high.1)
  intro a b
  constructor
  · intro edge
    obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 u.map u.inj u.full edge
    obtain ⟨xw,yw⟩ := small.2 x y xy
    rw [same x xw,same y yw]
    exact (et _ _ _).mp ((issue30_elem_entry Z ZV el _ _ _).mp xy)
  · intro edge
    obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP ZV) ZN.1 v.map v.inj v.full edge
    obtain ⟨xw,yw⟩ := high.2 x y xy
    obtain ⟨a,aw,rfl⟩ := down xw
    obtain ⟨b,bw,rfl⟩ := down yw
    rw [← same a aw,← same b bw]
    exact (es _ _ _).mp ((issue30_elem_entry Z ZV el _ _ _).mpr xy)

theorem issue30_common_family {A F : M.Domain} (small : Issue30SmallFamily Z w A F) :
    u.map F = v.map (j F) := by
  let ρ : Env M 3 := ⟨fun i => [w,A,F].get i,fun _ => w⟩
  have high : Issue30SmallFamily ZV (j w) (j A) (j F) := by
    apply (issue30SmallFamily_sat_l ZV (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    apply (el _ (issue30SmallFamily_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
    exact (issue30SmallFamily_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2)).mpr small
  have es := image_entry_iff_l u.map u.inj u.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have et := image_entry_iff_l v.map v.inj v.full (KP.exists_pair (ZF.modelsKP ZV)) ZN.1
  apply Structure.IsSetRelation.eq_of_pairMember_iff ZN.1
    (issue30_relation_image Z ZN u small.1.1) (issue30_relation_image ZV ZN v high.1.1)
  intro a b
  constructor
  · intro edge
    obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 u.map u.inj u.full edge
    obtain ⟨xw,yy⟩ := small.2.2 x y xy
    rw [same x xw,issue30_common_relation Z ZV ZN u v el hw same yy]
    exact (et _ _ _).mp ((issue30_elem_entry Z ZV el _ _ _).mp xy)
  · intro edge
    obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP ZV) ZN.1 v.map v.inj v.full edge
    have here := v.mem.mpr (high.2.2 x y xy).1
    rw [← issue30_common_omega Z ZV ZN u v el hw] at here
    obtain ⟨a,aw,eq⟩ := (u.full w _).mp here
    obtain rfl := v.inj ((same a aw).symm.trans eq)
    have aa := (issue30_elem_mem el _ _).mpr ((high.2.1 _).mpr ⟨y,xy⟩)
    obtain ⟨b,ab⟩ := (small.2.1 a).mp aa
    obtain rfl := high.1.2 _ _ _ ((issue30_elem_entry Z ZV el _ _ _).mp ab) xy
    rw [← same a aw,← issue30_common_relation Z ZV ZN u v el hw same (small.2.2 a b ab).2]
    exact (es _ _ _).mp ab

#print axioms issue30_common_family
#print axioms issue30_common_subset
#print axioms issue30_common_relation
end UltimateL.Intro.WeakCollapse
