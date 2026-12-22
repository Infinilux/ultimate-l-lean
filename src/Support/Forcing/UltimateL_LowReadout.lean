import UltimateL_LowCode

/-!
# Reading the recovered code on a ground rank

Only set union in VΘ, not a blanket KP or ZF assumption on VΘ, is
needed to compare the seed definition and the low capture test.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace

universe u v w

section
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}
    {A : M.Domain} {na : Nonempty {x // M.mem x A}}
local notation "V" => rt_model_l A na

theorem rank_union (z : M.Models ZF) {θ : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) θ A) (x : (V).Domain) :
    ∃ b, (V).IsUnionOf b x := by
  obtain ⟨B, h⟩ := KP.exists_union (ZF.modelsKP z) x.val
  have ok := ft_support_rank_l (kp_pair_l (ZF.modelsKP z)) z rank x.property h
  refine ⟨⟨B, ok⟩, fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨y, hy, ty⟩ := (h t.val).mp ht
    exact ⟨⟨y, v_transitive_l _ rank _ x.property _ hy⟩, hy, ty⟩
  · rintro ⟨y, hy, ty⟩
    exact (h t.val).mpr ⟨y.val, hy, ty⟩

theorem union_reflect {j : D.Domain → N.Domain} (pe : Pe_d (M := D) (N := N) j)
    (x : D.Domain) (hu : ∃ y, N.IsUnionOf y (j x)) : ∃ t, D.IsUnionOf t x := by
  let ρ : Env D 1 := ⟨fun _ => x, fun _ => x⟩
  have read (L : Structure.{w}) (η : Env L 1) :
      Formula.satisfies η (.existsE (Formula.isUnion .newest (.bound 1))) ↔
        ∃ t, L.IsUnionOf t (η.bound 0) :=
    (Formula.satisfies_exists_iff ..).trans
      (exists_congr fun t => Formula.satisfies_isUnion_iff (η.push t) .newest (.bound 1))
  have big : Formula.satisfies (image_env_l (M := D) (N := N) j ρ)
      (.existsE (Formula.isUnion .newest (.bound 1))) := by
    rw [Formula.satisfies_exists_iff]
    obtain ⟨y, hy⟩ := hu
    exact ⟨y, (Formula.satisfies_isUnion_iff _ _ _).mpr hy⟩
  exact (read D ρ).mp ((pe _ (by change (Formula.isUnion (Term.newest : Term 2) (.bound 1)).FreeClosed; simp -implicitDefEqProofs) ρ).mpr big)

/-- A membership-full inclusion from the target of the inverse map
to the outer universe transports the low capture test. -/
theorem caught_induced {j : D.Domain → M.Domain} (pe : Pe_d (M := D) (N := M) j)
    (b P : D.Domain) (bp : D.mem b P)
    (has : ∃ t, D.IsUnionOf t b)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    (L : N.Domain)
    (window : ∀ x, towerSupport M (j b) x →
      (N.mem (e x) L ↔ ∃ t, j t = x)) :
    Caught L (e (j b)) ↔ Induced D M j P b := by
  obtain ⟨T, hT⟩ := has
  have seed : LocalGeneric.trace (fun x => N.mem (e x) L) (towerSupport M (j b)) =
      image D M j T := by
    rw [← seed_image pe hT]
    funext x
    apply propext
    exact ⟨fun h => ⟨(window x h.2).mp h.1, h.2⟩,
      fun h => ⟨(window x h.2).mpr h.1, h.2⟩⟩
  rw [caught_iff e inj full (X := fun x => N.mem (e x) L) (fun _ => Iff.rfl), seed]
  constructor
  · exact fun h => ⟨bp, T, hT, h⟩
  · rintro ⟨_, S, hs, h⟩
    rw [← seed_image pe hs] at h
    rw [← seed_image pe hT]
    exact h

end

variable {M N : Structure.{u}} {a : Parameters M} {K : M.Domain → Prop}
    {e : M.Domain → N.Domain} {U Y B π σ d L W f g : N.Domain}
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (nb : Nonempty {x // N.mem x B}) (na : Nonempty {x // M.mem x a.thetaRank})
local notation "D" => rt_model_l B nb
local notation "V" => rt_model_l a.thetaRank na

include h in
theorem CollapsedSide.caught_low (z : M.Models ZF)
    (data : a.RankData (kp_pair_l (ZF.modelsKP z)))
    {j : (D).Domain → (V).Domain} (pe : Pe_d (M := D) (N := V) j)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val)
    (hl : Trace N U (e a.low) L) {P b : (D).Domain}
    (jp : (j P).val = a.tower) (bp : N.mem b.val P.val) :
    Caught L (e (j b).val) ↔ Induced D V j P b := by
  let i := fun x : (V).Domain => e x.val
  have inj : Function.Injective i := fun _ _ eq => Subtype.ext (h.inj eq)
  have full (t : (V).Domain) y : N.mem y (i t) ↔ ∃ x, (V).mem x t ∧ i x = y := by
    refine (h.full t.val y).trans ?_
    exact ⟨fun ⟨x, xt, eq⟩ =>
      ⟨⟨x, v_transitive_l _ data.middleRank _ t.property x xt⟩, xt, eq⟩,
      fun ⟨x, xt, eq⟩ => ⟨x.val, xt, eq⟩⟩
  refine caught_induced pe b P bp
    (union_reflect pe b (rank_union z data.middleRank (j b))) i inj full L ?_
  rintro x ⟨s, sb, xs⟩
  have tr := v_transitive_l _ data.lowRank
  have bt : M.mem (j b).val a.tower :=
    jp ▸ (show M.mem (j b).val (j P).val from (mem_iff pe b P).mp bp)
  have bl := tr _ (data.lowInside a.tower (by simp [Parameters.lowNames])) _ bt
  have xl := tr s.val (tr _ bl s.val sb) x.val xs
  rw [range x]
  constructor
  · intro hit
    obtain ⟨y, hy, eq⟩ := (h.realized _).mp ((hl _).mp hit).1
    exact h.inj eq ▸ hy
  · exact fun kx => (hl _).mpr ⟨(h.realized _).mpr ⟨_, kx, rfl⟩,
      (image_member_l e h.inj h.full).mpr xl⟩

end UltimateL.CoveringInternal
