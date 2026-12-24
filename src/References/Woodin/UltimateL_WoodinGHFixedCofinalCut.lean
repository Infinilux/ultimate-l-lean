import UltimateL_WoodinGHFixedMinimumRealCof
import UltimateL_WoodinGHFixedSmallerTail
import UltimateL_WoodinGHFixedHfGraph
import UltimateL_WoodinGHGeneratorRoot
import UltimateL_WoodinGHUnionTraceGap
import UltimateL_WoodinGHUnionGeneratingTheta

/-! A uniform bound below the first root separates all
proper seed models from the generating ones. The original marked set
and its high decoder are retained throughout. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal FilterZF Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Intro.Wadge
open UltimateL.Sealing UltimateL.Sealing.Levy UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I x f g A S U β q α X D : M.Domain}

set_option maxHeartbeats 2100000 in
theorem gh_fixed_root_generates (gap : GhIndexedGap Z w R θ I x f g)
    (gen : GhGeneratingTests (M:=M) R x f g) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (first : GhFirstRootAt (M:=M) S x β) :
    ∀ z, La_d S z := by
  obtain ⟨Y,_,tr,ready,root⟩ := first.1
  have named := (gh_named_root_iff_named_generator Z gap.real gap.theta seed gap.xr
    decode decode_closed).mpr ⟨A,S,Y,seed.contains_left Z,ar,seed,tr,ready,root⟩
  obtain ⟨B,br,bs,ok⟩ := (gh_named_original_root_iff_alternative_graph Z gap.real gap.dc
    gap.theta ar seed gap.xr gap.idx decode decode_closed).mp named
  obtain ⟨T,t⟩ := seed_exists Z B R
  exact fun z => gh_real_seed_monotone_param Z seed bs t (gen decode decode_closed B br ok T t z)

/-- All the real sets of every proper model are in the *same* rank
view X, with a uniform bound on their internal Thetas. -/
def GhFixedProperCut (R θ X c : M.Domain) : Prop :=
  ∀ B T, M.MemberSubset B R → ∀ t : Seed (M:=M) B R T, ∀ η, ThetaAt Z t η →
    ((∀ z, La_d T z) ∧ η = θ) ∨
    (M.mem η c ∧ ∀ H, M.MemberSubset H R → La_d T H → M.mem H X)

set_option maxHeartbeats 3100000 in
theorem gh_fixed_high_proper_cut (gap : GhIndexedGap Z w R θ I x f g)
    (gen : GhGeneratingTests (M:=M) R x f g) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (first : GhFirstRootAt (M:=M) S x β)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (frame : GhCutFrame Z U w q x α X D) (high : ¬ M.SuccessorOf α w)
    (cover : ∀ H, M.MemberSubset H R → M.mem H U → M.mem H X) :
    ∃ b, M.mem b β ∧ ∀ c, M.mem b c → M.mem c β → GhFixedProperCut Z R θ X c := by
  have full := gh_fixed_root_generates Z gap gen ar seed first
  obtain ⟨b,bb,bd⟩ := gh_fixed_cut_inner_theta Z gap.real gap.ad ar seed lev su ready gap.xr frame high
  refine ⟨b,bb,?_⟩
  intro c bc cb B T br t η ht
  by_cases inside : La_d T A
  · have all := fun z => gh_real_seed_monotone_param Z t inside seed (full z)
    exact .inl ⟨all,gh_union_theta_top Z gap.theta t ht all⟩
  let N := relativeModel Z T
  let W := la_model_zf_l T Z t.transitive
  let inner := la_inner_l Z t.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  let r := t.real Z
  obtain ⟨v,low⟩ := Wadge.reflect_reals Z W inner (r:=r) gap.real
  have vw := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full low.1 gap.real.1
  have up : Baire_d J (e.map v) (e.map r) := vw.symm ▸ gap.real
  have miss : ∀ h, e.map h ≠ A := by
    intro h eq
    apply inside
    rw [←eq]
    exact h.property
  obtain ⟨j,rfl,th⟩ := ht
  have sub := bd W e low rfl miss th
  have oj := gh_seed_theta_ordinal Z t (show ThetaAt Z t j.val from ⟨j,rfl,th⟩)
  have co := lev.1.mem cb
  refine .inr ⟨?_,?_⟩
  · rcases KP.ordinal_trichotomy_l K oj (co.mem bc) with eq|lt|gt
    · exact eq.symm ▸ bc
    · exact co.transitive b bc _ lt
    exact (KP.mem_irrefl_d K b (sub b gt)).elim
  intro H hr ht'
  let p : N.Domain := ⟨H,ht'⟩
  have pr : N.MemberSubset p r := fun y hy => hr y.val hy
  exact cover H hr (gh_fixed_smaller_real_set Z W e up low gap.ad ar miss seed
    (ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2) su ready pr)

/-- Every set above the cut in the ambient Wadge ranking generates
the whole universe, even if it does not pass the marked test. -/
theorem gh_fixed_cut_generates {c Q ξ G B ρ T : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g) (cut : GhFixedProperCut Z R θ X c)
    (rw : RankedWadge (D:=M) w R Q ξ G) (rank : Rd_entry_d B ρ G)
    (above : M.MemberSubset c ρ) (t : Seed (M:=M) B R T) : ∀ z, La_d T z := by
  obtain ⟨j,th⟩ := theta_exists (la_model_zf_l T Z t.transitive) (t.real Z)
  have hj : ThetaAt Z t j.val := ⟨j,rfl,th⟩
  have br := (rw.1 B).mp (rw.2.2.1.bound_l rank).1
  rcases cut B T br t j.val hj with ⟨all,_⟩|⟨small,_⟩
  · exact all
  have lt := (gh_union_seed_rank_iff Z gap.real rw
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) t hj rank).mp (t.contains_left Z)
  exact (KP.mem_irrefl_d K ρ ((rw.2.1.mem (rw.2.2.1.bound_l rank).2).transitive _ (above _ small) _ lt)).elim

#print axioms gh_fixed_root_generates
#print axioms gh_fixed_high_proper_cut
#print axioms gh_fixed_cut_generates
end UltimateL.Intro.RankMarker
