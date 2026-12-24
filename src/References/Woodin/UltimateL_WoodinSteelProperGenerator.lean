import UltimateL_WoodinSteelInitialSegmentRecovery
import UltimateL_WoodinGHSeedCone
/-! The proper one-generator alternative in Steel 6.4, Case 2. The ambient
universe need not satisfy AD. Use semilinearity only inside the specified
one-generator model, and use its own ordinal rank for Wadge degrees. -/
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

include t in
set_option maxHeartbeats 2500000 in
theorem outside_single_seed {w : M.Domain} (real : Baire_d I w R)
    (hr : ∀ B, M.mem B H → M.MemberSubset B R)
    (closed : ∀ a b, M.mem a H → Cm_d R a b → M.mem b H)
    (pre : ∀ a b, M.MemberSubset a R → M.mem b H → Reduces (M:=M) w R a b → M.mem a H)
    (ranking : ∀ (v : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v r →
      UnaryWadgeSemilinearity v r ∧ ∃ P α G : N.Domain, RankedWadge v r P α G)
    (global : La_d T E) (missing : ¬ La_d S E) :
    ∃ D, M.mem D H ∧ ¬ La_d S D := by
  classical
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩
  obtain ⟨v,hv⟩ := UltimateL.Intro.Wadge.reflect_reals Z W (la_inner_l Z s.transitive) (r:=r) real
  have ev : w = i.map v := real.1.eq_l Z.1 (image_omega_kp_l i.map i.inj i.full W (ZF.modelsKP Z) hv.1)
  obtain ⟨semi,P,α,G,rank⟩ := ranking v hv
  apply Classical.byContradiction
  intro no
  have contained : M.MemberSubset H (i.map P) := by
    intro b bh
    have bl : La_d S b := Classical.byContradiction fun n => no ⟨b,bh,n⟩
    let a : N.Domain := ⟨b,bl⟩
    exact i.mem.mpr ((rank.1 a).mpr ((image_subset_iff_l i.map i.inj i.full).mp (hr b bh)))
  have comp (a b : N.Domain) (ah : M.mem (i.map a) H) (ab : Cm_d r a b) : M.mem (i.map b) H := by
    apply closed _ _ ah
    intro y
    constructor
    · intro h
      obtain ⟨z,zb,rfl⟩ := (i.full b y).mp h
      obtain ⟨zr,za⟩ := (ab z).mp zb
      exact ⟨i.mem.mpr zr,fun q => za (i.mem.mp q)⟩
    · rintro ⟨yr,ya⟩
      obtain ⟨z,zr,rfl⟩ := (i.full r y).mp yr
      exact i.mem.mpr ((ab z).mpr ⟨zr,fun q => ya (i.mem.mpr q)⟩)
  have down (a b : N.Domain) (ar : N.MemberSubset a r) (bh : M.mem (i.map b) H)
      (red : Reduces (M:=N) v r a b) : M.mem (i.map a) H :=
    pre _ _ ((image_subset_iff_l i.map i.inj i.full).mpr ar) bh
      (ev ▸ reduces_image_on_all_reals W Z i hv red)
  obtain ⟨h,eq⟩ := initial_segment_carried Z W i hv semi rank contained comp down
  change h.val = H at eq
  exact missing (gh_real_seed_monotone_param Z s (eq ▸ h.property) t global)

#print axioms outside_single_seed
end UltimateL.Intro.RankMarker.SteelCaseTwo
