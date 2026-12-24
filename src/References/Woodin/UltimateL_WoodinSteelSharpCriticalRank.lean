import UltimateL_WoodinSteelSharpSelfEmbedding
/-! A critical elementary self-embedding of the original marked model fixes its
entire native rank segment pointwise. No agreement about outer power sets or
amenability of the embedding to its source is required. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {j : N.Domain → N.Domain}
abbrev FullElementary {A B : Structure.{0}} (f : A.Domain → B.Domain) :=
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env A n,
    Formula.satisfies (image_env_l f ρ) φ ↔ Formula.satisfies ρ φ
variable (elem : FullElementary (A:=N) (B:=N) j)
include elem in
theorem elementary_membership (x y : N.Domain) : N.mem (j x) (j y) ↔ N.mem x y := by
  let ρ : Env N 2 := ⟨fun i => [x,y].get i,fun _ => x⟩
  exact elem (.mem (.bound 0) (.bound 1)) (by trivial) ρ

include elem in
theorem elementary_subset (x y : N.Domain) : N.MemberSubset (j x) (j y) ↔ N.MemberSubset x y := by
  let ρ : Env N 2 := ⟨fun i => [x,y].get i,fun _ => x⟩
  let φ : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
  exact (Formula.satisfies_subset_iff (image_env_l j ρ) _ _).symm.trans
    ((elem φ ((Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩) ρ).trans (Formula.satisfies_subset_iff ρ _ _))

include elem in
theorem elementary_rank (x y : N.Domain) : V_d J (j x) (j y) ↔ V_d J x y := by
  let ρ : Env N 2 := ⟨fun i => [x,y].get i,fun _ => x⟩
  let φ : Formula 1 2 := v_m kpair_convention_l (.bound 0) (.bound 1)
  exact (v_sat_l J W.1 (image_env_l j ρ) _ _).symm.trans
    ((elem φ (v_m_freeClosed _ _ _ rfl rfl) ρ).trans (v_sat_l J W.1 ρ _ _))

include Z elem in
set_option maxHeartbeats 3500000 in
theorem critical_rank_fixed {S U : M.Domain} {κ V : N.Domain}
    (rank : V_d J κ V) (crit : ∀ i, N.mem i κ → j i=i)
    (graph : ∀ x y, TraceShift (M:=M) S (ι.map κ) U (ι.map x) (ι.map y) ↔ j x=y) :
    ∀ x, N.mem x V → j x=x := by
  let κ₀ := ι.map κ
  let V₀ := ι.map V
  let V₁ := ι.map (j V)
  obtain ⟨F,fn,root⟩ := rank
  let F₀ := ι.map F
  have rk : V_d J κ V := ⟨F,fn,root⟩
  have entry := image_entry_iff_l ι.map ι.inj ι.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have mem x y := elementary_membership elem x y
  have sub x y := elementary_subset elem x y
  obtainₛ B,read := ⟪a ∈ κ₀ | ∃ A, rd_entry0_sat_l(a,A,F₀) ∧ ∃ x ∈ V₀,
    x ⊆ A ∧ ∃ y ∈ V₁, TraceShift(S,κ₀,U,x,y) ∧ ¬ GhEqual(y,x)⟫
  have make {a A x} (edge : Rd_entry_d a A F) (xA : N.MemberSubset x A) (ne : j x≠x) :
      M.mem (ι.map a) B := by
    have ak := (fn.1.2.2 a).mpr ⟨A,edge⟩
    have xv := (root x).mpr ⟨a,A,edge,xA⟩
    refine (read _).mpr ⟨ι.mem.mpr ak,ι.map A,(entry _ _ _).mp edge,ι.map x,ι.mem.mpr xv,?_,
      ι.map (j x),ι.mem.mpr ((mem x V).mpr xv),(graph x _).mpr rfl,fun eq => ne (ι.inj eq)⟩
    intro t tx
    obtain ⟨b,bx,rfl⟩ := (ι.full x t).mp tx
    exact ι.mem.mpr (xA b bx)
  intro x₀ hx
  apply Classical.byContradiction
  intro ne₀
  obtain ⟨a₀,A₀,edge₀,sub₀⟩ := (root x₀).mp hx
  obtain ⟨a,ab,least⟩ := KP.mem_minimal_exists_d K ⟨ι.map a₀,make edge₀ sub₀ ne₀⟩
  obtain ⟨ak,Y,aY,x,xv,xy,y,yv,shift,ne⟩ := (read a).mp ab
  obtain ⟨a',ak',rfl⟩ := (ι.full κ a).mp ak
  obtain ⟨A,ia⟩ := (fn.1.2.2 a').mp ak'
  have f' := KP.kp_function_image_l (ZF.modelsKP W) K ι.map ι.inj ι.full fn.1.2.1
  obtain rfl := f'.2 _ _ _ aY ((entry _ _ _).mp ia)
  obtain ⟨x',_,rfl⟩ := (ι.full V x).mp xv
  obtain ⟨y',_,rfl⟩ := (ι.full _ y).mp yv
  obtain rfl := (graph _ _).mp shift
  have xA : N.MemberSubset x' A := fun t hx => ι.mem.mp (xy _ (ι.mem.mpr hx))
  have ra : V_d J a' A := fn.recursionValue_of_pairMember ak' ia
  have fA : j A=A := ZF.v_unique_l J W (crit _ ak' ▸ (elementary_rank W elem a' A).mpr ra) ra
  have yA : N.MemberSubset (j x') A := fA ▸ (sub x' A).mpr xA
  have fix {t} (ht : N.mem t A) : j t=t := by
    obtain ⟨b,G,ba,rg,tg⟩ := (ZF.v_unfold_l J W ra t).mp ht
    obtain ⟨G',ib⟩ := (fn.1.2.2 b).mp ((v_ordinal_l J rk).transitive a' ak' b ba)
    obtain rfl := ZF.v_unique_l J W rg (fn.recursionValue_of_pairMember
      ((v_ordinal_l J rk).transitive a' ak' b ba) ib)
    exact Classical.byContradiction fun moved => least _ (make ib tg moved) (ι.mem.mpr ba)
  apply ne
  apply congrArg ι.map
  apply W.1.eq_of_same_members
  intro t
  exact ⟨fun ht => (mem t x').mp ((fix (yA t ht)).symm ▸ ht),
    fun ht => (fix (xA t ht)) ▸ (mem t x').mpr ht⟩

#print axioms critical_rank_fixed
end UltimateL.Intro.RankMarker.SteelCaseTwo
