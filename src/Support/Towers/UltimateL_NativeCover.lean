import UltimateL_NativeCollapse
import UltimateL_GenericCover
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.CumulativeFunction

/-!
# Feeding the actual covering lemma into the full-tower factor

The ground universe W need not be the target N = V_Θ of the inverse
collapse.  A regularity calculation puts the cover and its cardinality
witness inside V_Θ. The inclusion is only membership-full and injective;
in particular it need not be elementary.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.CoveringInternal UltimateL.CaptureModel
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {W : Structure.{w}}
  {j : M.Domain → N.Domain} {ι : N.Domain → W.Domain}

theorem reflect_injection (n : N.Models KP) (w : W.Models KP)
    (inj : Function.Injective ι)
    (full : ∀ a y, W.mem y (ι a) ↔ ∃ x, N.mem x a ∧ ι x = y)
    {s i f : N.Domain} (h : W.IsSetInjectionFromTo (kp_pair_l w) (ι f) (ι s) (ι i)) :
    N.IsSetInjectionFromTo (kp_pair_l n) f s i := by
  let ρ : Env N 3 := ⟨Fin.cases s (Fin.cases i (fun _ => f)), fun _ => i⟩
  have graph : Fn0_d (M := N) s i f :=
    (fn0_sat_l n.1 ρ .newest (.bound 1) (.bound 2)).mp
      ((delta0_image_l ι inj full (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ).mpr
        ((fn0_sat_l w.1 (image_env_l ι ρ) .newest (.bound 1) (.bound 2)).mpr
          (fn0_of_function_l w h.1)))
  exact ⟨fn0_function_l n graph, fun x y z hx hy =>
    inj (h.2 (ι x) (ι y) (ι z) (KP.kp_edge_image_l n w ι inj full hx)
      (KP.kp_edge_image_l n w ι inj full hy))⟩

/-- A δ-small subset of V_Θ, with Θ regular above δ, is in V_Θ and
has a cardinality witness there. -/
theorem small_in_rank (z : W.Models ZF) {δ θ V s : W.Domain}
    (reg : W.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) θ)
    (card : W.IsCardinal (kp_pair_l (ZF.modelsKP z)) δ)
    (lt : W.mem δ θ) (rank : V_d (kp_pair_l (ZF.modelsKP z)) θ V)
    (sub : W.MemberSubset s V) (size : W.CardinalLess (kp_pair_l (ZF.modelsKP z)) s δ) :
    W.mem s V ∧ ∃ i f, W.mem i δ ∧ W.mem f V ∧
      W.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) f s i := by
  let w := ZF.modelsKP z
  let I := kp_pair_l w
  obtain ⟨i, hi, bound⟩ := ZF.ordinal_small_bound_l I z card.1 size
  obtain ⟨η, g, hη, _, bij⟩ := ZF.small_enumeration_l I z card hi bound
  have hηθ := reg.isCardinal.1.transitive δ lt η hη
  have enum : W.IsSetFunctionFromTo I g η V := ⟨bij.1.1.1, bij.1.1.2.1,
    fun a ha => (bij.1.1.2.2 a ha).imp fun b hb => ⟨sub b hb.1, hb.2⟩⟩
  obtain ⟨β, B, hβ, hB, fn⟩ := ZF.v_small_range_l z reg hηθ
    (ZF.exists_inclusionInjection z I (fun _ h => h)) rank enum
  have sv : W.mem s V := by
    apply v_subset_mem_l I rank (ZF.v_mem_l I z hB rank hβ)
    intro x hx
    obtain ⟨a, _, ha⟩ := bij.2 x hx
    exact fn.output_mem_of_pairMember ha
  obtain ⟨f, hf⟩ := bound
  have iv := ZF.v_ordinal_mem_l I z rank (reg.isCardinal.1.transitive δ lt i hi)
  obtain ⟨Y, yv, sy, iy⟩ := v_joint_bound_l I rank sv iv
  refine ⟨sv, i, f, hi, v_relation_mem_l I rank reg.isLimitOrdinal yv ?_, hf⟩
  intro p hp
  obtain ⟨a, ha, b, hb, code⟩ := (fn0_of_function_l w hf.1).1 p hp
  exact ⟨a, sy a ha, b, iy b hb, code⟩

section Ground
variable (C : W.Models ZFC) (n : N.Models KP) {a : Prelim.Parameters W}
  {D T G P R : W.Domain} {K : W.Domain → Prop} {δ : M.Domain}
local notation "zW" => ZFC.models_zf_l C
local notation "kw" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- The universe below Θ is exactly the transitive range of ι and
the inverse collapse j maps onto the trace of the generic union. -/
structure GroundWindow (W : Structure.{w}) (N : Structure.{v}) (M : Structure.{u})
    (ι : N.Domain → W.Domain) (j : M.Domain → N.Domain) (a : Prelim.Parameters W)
    (δ : M.Domain) (K : W.Domain → Prop) : Prop where
  inj : Function.Injective ι
  full : ∀ b y, W.mem y (ι b) ↔ ∃ x, N.mem x b ∧ ι x = y
  rank : ∀ x, W.mem x a.thetaRank ↔ ∃ b, ι b = x
  cut : ι (j δ) = a.delta
  range : ∀ x, (∃ b, j b = x) ↔ unionK W K (ι x)

theorem small_cover (win : GroundWindow W N M ι j a δ K) (data : a.Data I)
    (strong : W.IsStrongLimitCardinal I a.delta)
    (sk : SkolemGraph I a.omega a.high D T G a.relation)
    (codes : ∀ L, a.HighCond I L →
      GraphCodes I a.omega a.high a.smallPower L a.delta T G a.relation)
    (side : Side a I P R) (gen : Generic_d W P R P K) (x : N.Domain) :
    ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y) := by
  obtain ⟨s, su, sp, xs⟩ := generic_covers C data strong sk codes side gen
    ((win.rank (ι x)).mpr ⟨x, rfl⟩)
  obtain ⟨sub, small⟩ := (data.measureData.space s).mp sp
  have lt := data.thetaRegular.isCardinal.1.transitive
    a.lowHeight data.thetaAbove a.delta (data.toRankData.delta_low zW)
  obtain ⟨sv, i, f, hi, fv, hf⟩ := small_in_rank zW data.thetaRegular
    data.regular.isCardinal lt data.middleRank sub small
  obtain ⟨y, rfl⟩ := (win.rank _).mp sv
  obtain ⟨Y, rfl⟩ := (win.range y).mpr su
  obtain ⟨F, rfl⟩ := (win.rank _).mp fv
  rw [← win.cut] at hi
  obtain ⟨b, hb, rfl⟩ := (win.full _ _).mp hi
  exact ⟨Y, (KP.kp_mem_image_l ι win.inj win.full).mp xs, b, hb, F,
    reflect_injection n kw win.inj win.full hf⟩


include n in
theorem GroundWindow.cardinal (win : GroundWindow W N M ι j a δ K)
    (e : Pe_d (M := M) (N := N) j) (m : M.Models KP)
    (data : a.Data I) : M.IsCardinal (kp_pair_l m) δ := by
  have high : W.IsCardinal I (ι (j δ)) := win.cut.symm ▸ data.regular.isCardinal
  have mid := KP.kp_cardinal_reflect_l n kw ι win.inj win.full high
  let ρ : Env M 1 := ⟨fun _ => δ, fun _ => δ⟩
  exact (Formula.satisfies_isCardinal_iff (kp_pair_l m) m.1 ρ .newest).mp
    ((e _ (by simp -implicitDefEqProofs) ρ).mpr
      ((Formula.satisfies_isCardinal_iff (kp_pair_l n) n.1 (image_env_l j ρ) .newest).mpr mid))

/-- For the full tower the actual covering lemma on the ground side
forcing suffices for surjectivity on the whole ambient V_Θ. -/
theorem full_surjective (win : GroundWindow W N M ι j a δ K) (data : a.Data I)
    (strong : W.IsStrongLimitCardinal I a.delta)
    (sk : SkolemGraph I a.omega a.high D T G a.relation)
    (codes : ∀ L, a.HighCond I L →
      GraphCodes I a.omega a.high a.smallPower L a.delta T G a.relation)
    (side : Side a I P R) (gen : Generic_d W P R P K)
    (e : Pe_d (M := M) (N := N) j) (c : M.Models ZFC)
    {ω V Q S : M.Domain} (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) δ V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) ω V Q)
    (order : OrderGraph M Q S) (g : Generic_d M Q S Q (Induced M N j Q))
    (wf : WellFounded N.mem) (height : SameHeight M N δ (j δ)) :
    Function.Surjective (factor e n (ZFC.models_zf_l c) order g) := by
  intro x
  have card := GroundWindow.cardinal C n win e (ZF.modelsKP (ZFC.models_zf_l c)) data
  exact full_at e n c hω lim rank carrier order g wf height card
    (small_cover C n win data strong sk codes side gen x)

end Ground

/-- The equality of the two heights is normally proved in a common
extension. Transport it back along two transitive inclusions; no equality
of the two host types is required. -/
theorem same_height_of_eq {δ : M.Domain} {θ : N.Domain}
    (l : M.Domain → W.Domain) (r : N.Domain → W.Domain)
    (li : Function.Injective l) (ri : Function.Injective r)
    (lf : ∀ a y, W.mem y (l a) ↔ ∃ x, M.mem x a ∧ l x = y)
    (rf : ∀ a y, W.mem y (r a) ↔ ∃ x, N.mem x a ∧ r x = y)
    (eq : l δ = r θ) : Nonempty (SameHeight M N δ θ) := by
  have existsLift (a : Factor.Elem N θ) : ∃ b : Factor.Elem M δ, l b.val = r a.val := by
    have h := (KP.kp_mem_image_l r ri rf).mpr a.property
    rw [← eq] at h
    obtain ⟨b, hb, hb'⟩ := (lf _ _).mp h
    exact ⟨⟨b, hb⟩, hb'⟩
  let f a := Classical.choose (existsLift a)
  have fs a : l (f a).val = r a.val := Classical.choose_spec (existsLift a)
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · intro a b h
    apply Subtype.ext
    apply ri
    rw [← fs a, ← fs b, h]
  · intro b
    have h := (KP.kp_mem_image_l l li lf).mpr b.property
    rw [eq] at h
    obtain ⟨a, ha, ha'⟩ := (rf _ _).mp h
    exact ⟨⟨a, ha⟩, Subtype.ext (li ((fs _).trans ha'))⟩
  · intro a b
    rw [← KP.kp_mem_image_l r ri rf, ← KP.kp_mem_image_l l li lf, fs a, fs b]

end UltimateL.Seed
