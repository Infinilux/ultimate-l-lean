import UltimateL_NativeFactor
import YesMetaZFC.SetTheory.Stationary.CountableTowerSeed
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-!
# Surjectivity on the full tower: Poveda, Claim 2.17.2

We first show that k contains σ''ξ as a *set* in its range; the same
argument works for either tower.  For the full tower the collapsed height
equals the old δ.  Consequently the range contains the order type of
each of these seeds.  Closure under application then suffices: a local
enumeration carries such an index to any given member of a small cover.
-/

namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.FullCoding UltimateL.Factor
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {U : Structure.{w}}
  {j : M.Domain → N.Domain} {k : U.Domain → N.Domain}

/-- An isomorphism of the actual membership relations below two points. -/
structure IsoBelow (U : Structure.{w}) (N : Structure.{v}) (q : U.Domain)
    (x : N.Domain) (k : U.Domain → N.Domain) : Prop where
  inj : Function.Injective k
  mem : ∀ a b, U.mem a b ↔ N.mem (k a) (k b)
  image : k q = x
  onto : ∀ y, N.mem y x → ∃ b, U.mem b q ∧ k b = y

theorem IsoBelow.bijective {q : U.Domain} {x : N.Domain}
    (h : IsoBelow U N q x k) :
    let f (a : Elem U q) : Elem N x := ⟨k a.val, h.image ▸ (h.mem _ _).mp a.property⟩
    Function.Injective f ∧ Function.Surjective f := by
  refine ⟨fun _ _ eq => Subtype.ext (h.inj (congrArg Subtype.val eq)), ?_⟩
  intro y
  obtain ⟨b, hb, he⟩ := h.onto y.val y.property
  exact ⟨⟨b, hb⟩, Subtype.ext he⟩

theorem iso_of_range (ek : Pe_d (M := U) (N := N) k) (eu : Extensional U)
    (en : Extensional N) {q : U.Domain} {x : N.Domain} (im : k q = x)
    (h : ∀ y, N.mem y x → ∃ b, k b = y) : IsoBelow U N q x k := by
  refine ⟨ek.injective_l eu en, mem_iff ek, im, ?_⟩
  intro y hy
  obtain ⟨b, rfl⟩ := h y hy
  exact ⟨b, (mem_iff ek b q).mpr (im.symm ▸ hy), rfl⟩

theorem intersect_map (ek : Pe_d (M := U) (N := N) k) (A x t : U.Domain) :
    Sp_inter_d (M := U) A x t ↔ Sp_inter_d (M := N) (k A) (k x) (k t) := by
  let ρ : Env U 3 := ⟨Fin.cases A (Fin.cases x (fun _ => t)), fun _ => A⟩
  exact (sp_inter_sat_l ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((ek _ (by simp -implicitDefEqProofs) ρ).trans
      (sp_inter_sat_l (image_env_l k ρ) .newest (.bound 1) (.bound 2)))

/-- Pull out just the needed part of a larger seed, retaining an actual
element of the ultrapower. -/
theorem cut_seed (e : Pe_d (M := M) (N := N) j) (ek : Pe_d (M := U) (N := N) k)
    (zu : U.Models KP) {A B : M.Domain} (sub : M.MemberSubset A B)
    (ha : ∃ q, k q = j A) (hb : ∃ q, AtSeed M N j B (k q)) :
    ∃ q, AtSeed M N j A (k q) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  obtain ⟨r, hr⟩ := sp_inter_exists_l zu s t
  have cap := (intersect_map ek s t r).mp hr
  rw [hs] at cap
  exact ⟨r, ht.restrict e sub cap⟩

/-- The transitive collapsed model and the ambient one have equal ordinal
height here. The order isomorphism compares δ̄ to δ, **not** σ(δ̄) by
application of the map σ to each member. -/
structure SameHeight (M : Structure.{u}) (N : Structure.{v})
    (δ : M.Domain) (θ : N.Domain) where
  f : Elem N θ → Elem M δ
  inj : Function.Injective f
  onto : Function.Surjective f
  mem : ∀ a b, N.mem a.val b.val ↔ M.mem (f a).val (f b).val

/-- For every ξ < θ its predecessor order appears as the order of an
actual trace of the corresponding β < δ. -/
theorem SameHeight.trace_type {δ : M.Domain} {θ : N.Domain}
    (s : SameHeight M N δ θ) (d : M.IsOrdinal δ) (o : N.IsOrdinal θ)
    (e : Pe_d (M := M) (N := N) j) (em : Extensional M) (en : Extensional N)
    (i : Elem N θ) {t : N.Domain} (seed : AtSeed M N j (s.f i).val t) :
    HasType N N.mem (fun x => N.mem x t) i.val := by
  let lift (x : Elem N i.val) : Elem N θ := ⟨x.val, o.transitive _ i.property _ x.property⟩
  let b x := j (s.f (lift x)).val
  refine image_type (o.mem i.property).transitive b ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (congrArg (fun i : Elem N θ => i.val) (s.inj (Subtype.ext (e.injective_l em en h))))
  · intro x y
    exact (mem_iff e _ _).symm.trans (s.mem (lift x) (lift y)).symm
  · intro x
    rw [seed x]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := s.onto ⟨y, d.transitive _ (s.f i).property _ hy⟩
      have hi := (s.mem a i).mpr (ha.symm ▸ hy)
      exact ⟨⟨a.val, hi⟩, congrArg j (congrArg Subtype.val ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, (s.mem (lift a) i).mp a.property, rfl⟩

/-- Internal membership-collapse data really gives the external predecessor
recursion; not an assumed absoluteness of order types. -/
theorem has_type {t γ : N.Domain} (h : Fo_type_d (M := N) t γ) :
    HasType N N.mem (fun x => N.mem x t) γ := by
  obtain ⟨ord, f, iso⟩ := h
  let π (x : Elem N t) := Classical.choose (iso.function.2.1 x.val x.property)
  have eval (x : Elem N t) : N.mem (π x) γ ∧ Rd_entry_d x.val (π x) f :=
    Classical.choose_spec (iso.function.2.1 x.val x.property)
  have surj (y : N.Domain) (hy : N.mem y γ) : ∃ x : Elem N t, π x = y := by
    obtain ⟨a, edge⟩ := iso.onto y hy
    let x : Elem N t := ⟨a, (iso.function.bound_l edge).1⟩
    exact ⟨x, iso.function.2.2 _ x.property _ (eval x).1 y hy (eval x).2 edge⟩
  refine ⟨π, fun y => ⟨surj y, ?_⟩, ?_⟩
  · rintro ⟨x, rfl⟩
    exact (eval x).1
  · intro a y
    constructor
    · intro hy
      obtain ⟨b, rfl⟩ := surj y (ord.transitive _ (eval a).1 _ hy)
      exact ⟨b, (iso.member _ _ _ _ (eval b).2 (eval a).2).mpr hy, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact (iso.member _ _ _ _ (eval b).2 (eval a).2).mp hb


theorem ordinal_iff (ek : Pe_d (M := U) (N := N) k) (a : U.Domain) :
    U.IsOrdinal a ↔ N.IsOrdinal (k a) := by
  let ρ : Env U 1 := ⟨fun _ => a, fun _ => a⟩
  exact (Formula.satisfies_isOrdinal_iff ρ .newest).symm.trans
    ((ek _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_isOrdinal_iff (image_env_l k ρ) .newest))

theorem sub_iff (ek : Pe_d (M := U) (N := N) k) (a b : U.Domain) :
    U.MemberSubset a b ↔ N.MemberSubset (k a) (k b) := by
  let ρ : Env U 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  exact (Formula.satisfies_subset_iff ρ .newest (.bound 1)).symm.trans
    ((ek _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_subset_iff (image_env_l k ρ) .newest (.bound 1)))

/-- The range contains the actual ordinary ordinal ξ. Only the
ultrapower needs an internal existence theorem for order types. -/
theorem in_range_of_trace (ek : Pe_d (M := U) (N := N) k) (z : U.Models ZF)
    (wf : WellFounded N.mem) (en : Extensional N) {a b : U.Domain} {ξ : N.Domain}
    (ord : N.IsOrdinal (k a)) (sub : N.MemberSubset (k b) (k a))
    (typ : HasType N N.mem (fun x => N.mem x (k b)) ξ) : ∃ q, k q = ξ := by
  obtain ⟨q, hq⟩ := fo_type_exists_l z ((ordinal_iff ek a).mpr ord) ((sub_iff ek b a).mpr sub)
  let ρ : Env U 2 := ⟨Fin.cases b (fun _ => q), fun _ => b⟩
  have kq : Fo_type_d (M := N) (k b) (k q) :=
    (fo_type_sat_l en (image_env_l k ρ) .newest (.bound 1)).mp
      ((ek _ (by simp -implicitDefEqProofs) ρ).mp
        ((fo_type_sat_l z.1 ρ .newest (.bound 1)).mpr hq))
  exact ⟨q, FullCoding.unique wf en (has_type kq) typ⟩

set_predicate Listing_d / listing_m (η y f) in M :=
  ⟪fn0_sat_l(η,y,f) ∧ ∀ x ∈ y, ∃ i ∈ η, rd_entry0_sat_l(i,x,f)⟫

set_predicate Defined_d / defined_m (f i) in M := ⟪∃ x, rd_entry0_sat_l(i,x,f)⟫

/-- The range of an elementary embedding is closed under actual function
application. The supplied output is recovered by uniqueness, not chosen
as an extra parameter. -/
theorem apply_range (ek : Pe_d (M := U) (N := N) k) (eu : Extensional U) (en : Extensional N)
    {η A f i x : N.Domain} (fn : Fn0_d (M := N) η A f) (edge : Rd_entry_d (M := N) i x f)
    (hf : ∃ p, k p = f) (hi : ∃ p, k p = i) : ∃ q, k q = x := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨a, rfl⟩ := hi
  let ρ : Env U 2 := ⟨Fin.cases F (fun _ => a), fun _ => a⟩
  have d : Defined_d (M := U) F a :=
    (defined_sat_l eu ρ .newest (.bound 1)).mp
      ((ek _ (by simp -implicitDefEqProofs) ρ).mpr
        ((defined_sat_l en (image_env_l k ρ) .newest (.bound 1)).mpr ⟨x, edge⟩))
  obtain ⟨q, hq⟩ := d
  let τ : Env U 3 := ⟨Fin.cases a (Fin.cases q (fun _ => F)), fun _ => a⟩
  have hit : Rd_entry_d (M := N) (k a) (k q) (k F) :=
    (rd_entry0_sat_l en (image_env_l k τ) .newest (.bound 1) (.bound 2)).mp
      ((ek _ (by simp -implicitDefEqProofs) τ).mp
        ((rd_entry0_sat_l eu τ .newest (.bound 1) (.bound 2)).mpr hq))
  exact ⟨q, fn.2.2 _ (fn.bound_l hit).1 _ (fn.bound_l hit).2 _ (fn.bound_l edge).2 hit edge⟩

/-- Read |Y| < θ by a cardinal bound at some ordinal strictly below θ. -/
def Small (n : N.Models KP) (θ Y : N.Domain) : Prop :=
  ∃ i, N.mem i θ ∧ N.CardinalLessOrEqual (kp_pair_l n) Y i

theorem small_pull (e : Pe_d (M := M) (N := N) j) (m : M.Models KP) (n : N.Models KP)
    {δ Y : M.Domain} (h : Small n (j δ) (j Y)) : Small m δ Y := by
  let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => Y), fun _ => δ⟩
  let body : Formula 1 3 := Formula.cardinalLessOrEqual kpair_convention_l (.bound 2) .newest
  have read : Formula.satisfies (image_env_l j ρ) (Formula.existsMem .newest body) := by
    obtain ⟨i, hi, size⟩ := h
    refine (Formula.satisfies_existsMem_iff _ _ _).mpr ⟨i, hi, ?_⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l n) n.1
      ((image_env_l j ρ).push i) (.bound 2) .newest).mpr size
  have pull := (e _ (by simp -implicitDefEqProofs [body]) ρ).mpr read
  obtain ⟨i, hi, size⟩ := (Formula.satisfies_existsMem_iff _ _ _).mp pull
  exact ⟨i, hi, (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l m) m.1
    (ρ.push i) (.bound 2) .newest).mp size⟩

theorem enumerate (e : Pe_d (M := M) (N := N) j) (Z : M.Models ZF) (n : N.Models KP)
    {δ Y : M.Domain} (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) δ)
    (h : Small n (j δ) (j Y)) :
    ∃ η f, M.mem η δ ∧ Listing_d (M := N) (j η) (j Y) (j f) := by
  obtain ⟨i, hi, size⟩ := small_pull e (ZF.modelsKP Z) n h
  obtain ⟨η, f, hη, _, bij⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z card hi size
  have list : Listing_d (M := M) η Y f := ⟨fn0_of_function_l (ZF.modelsKP Z) bij.1.1, bij.2⟩
  let ρ : Env M 3 := ⟨Fin.cases η (Fin.cases Y (fun _ => f)), fun _ => δ⟩
  exact ⟨η, f, hη, (listing_sat_l n.1 (image_env_l j ρ) .newest (.bound 1) (.bound 2)).mp
    ((e _ (by simp -implicitDefEqProofs) ρ).mp
      ((listing_sat_l Z.1 ρ .newest (.bound 1) (.bound 2)).mpr list))⟩

section Full
variable (e : Pe_d (M := M) (N := N) j) (n : N.Models KP)
    (C : M.Models ZFC) {ω δ V P R : M.Domain} (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P R P (Induced M N j P))
include hω lim rank carrier

/-- Full tower: every ordinal below the original cut is a factor value.
This is the step that fails at the countable tower's smaller cut. -/
theorem ordinal_range (wf : WellFounded N.mem) (s : SameHeight M N δ (j δ))
    {ξ : N.Domain} (hξ : N.mem ξ (j δ)) :
    ∃ q, factor e n (ZFC.models_zf_l C) order g q = ξ := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  let U := ft_structure_l Z order g
  let k := factor e n Z order g
  let i : Elem N (j δ) := ⟨ξ, hξ⟩
  let β := (s.f i).val
  have hβ : M.mem β δ := (s.f i).property
  obtain ⟨A, power⟩ := ZF.exists_powerSet Z β
  have gen := ft_power_generic_l C hω lim rank carrier order g (ZF.v_ordinal_mem_l I Z rank hβ) power
  obtain ⟨t, ht⟩ := seed e n Z order g gen (ft_power_union_l power)
  obtain ⟨a, ha⟩ := constant e n Z order g β
  have ek : Pe_d (M := U) (N := N) k := elementary e n C hω rank (Ft_carrier_d.refines_l I carrier) order g
  have uz := ZFC.models_zf_l (ft_models_zfc_l C hω rank (Ft_carrier_d.refines_l I carrier) order g)
  have typ := s.trace_type lim.1 ((ordinal_iff e δ).mp lim.1) e Z.1 n.1 i ht
  change k a = j β at ha
  have ord : N.IsOrdinal (k a) := ha.symm ▸ (ordinal_iff e β).mp (lim.1.mem hβ)
  have sub : N.MemberSubset (k t) (k a) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (ht x).mp hx
    exact ha.symm ▸ (mem_iff e y β).mp hy
  exact in_range_of_trace ek uz wf n.1 ord sub typ

/-- Surjectivity at a single covered element. No enumeration, graph
admissibility or order-type equation occurs among the inputs. -/
theorem full_at (wf : WellFounded N.mem) (s : SameHeight M N δ (j δ))
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ)
    {x : N.Domain} (cover : ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) :
    ∃ q, factor e n (ZFC.models_zf_l C) order g q = x := by
  let Z := ZFC.models_zf_l C
  let refs := Ft_carrier_d.refines_l (kp_pair_l (ZF.modelsKP Z)) carrier
  obtain ⟨Y, hx, size⟩ := cover
  obtain ⟨η, f, hη, fn, onto⟩ := enumerate e Z n card size
  obtain ⟨ξ, hξ, edge⟩ := onto x hx
  have lt := ((ordinal_iff e δ).mp lim.1).transitive _ ((mem_iff e _ _).mp hη) _ hξ
  exact apply_range (elementary e n C hω rank refs order g)
    (ft_extensional_l C hω rank refs order g) n.1 fn edge (constant e n Z order g f)
    (ordinal_range e n C hω lim rank carrier order g wf s lt)

/-- Full tower, Claim 2.17.2. The carrier of the restricted ultrapower
is the predecessor set of the appropriate constant in the raw ultrapower.
The ordinary-height comparison and the small cover are external hypotheses. -/
theorem full_iso (wf : WellFounded N.mem) (s : SameHeight M N δ (j δ))
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ)
    {X : M.Domain} {p : (ft_structure_l (ZFC.models_zf_l C) order g).Domain}
    (im : Ft_image_d (ZFC.models_zf_l C) order g X p)
    (cover : ∀ x, N.mem x (j X) → ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) :
    IsoBelow (ft_structure_l (ZFC.models_zf_l C) order g) N p (j X)
      (factor e n (ZFC.models_zf_l C) order g) := by
  let refs := Ft_carrier_d.refines_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) carrier
  exact iso_of_range (elementary e n C hω rank refs order g)
    (ft_extensional_l C hω rank refs order g) n.1 (factor_image e n _ order g im)
    (fun x hx => full_at e n C hω lim rank carrier order g wf s card (cover x hx))

end Full
end UltimateL.Seed
