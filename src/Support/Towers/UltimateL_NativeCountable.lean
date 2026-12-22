import UltimateL_NativeFull
import UltimateL_CountableCoding

/-!
# Claim 2.17.2, countable tower: stationary decoding in the actual quotient

The smallness of the *collapsed* cutoff prevents the full-tower order-type
argument.  Instead the union of a seed of ordinals is its supremum.  The
disjointness of a stationary sequence makes the relevant index uniquely
definable from this supremum and the sequence.  Its value under a local
enumeration is therefore in the factor range.  No definable decoder or
code-admission hypothesis is supplied to this proof.
-/

namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.Factor
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {U : Structure.{w}}
  {j : M.Domain → N.Domain} {k : U.Domain → N.Domain}

set_predicate Slice_d / slice_m (S u i) in M := ⟪∃ A, rd_entry0_sat_l(i,A,S) ∧ u ∈ A⟫

set_predicate Labelled_d / labelled_m (S u) in M := ⟪∃ i, Slice_d(S,u,i)⟫

def Disjoint (N : Structure.{v}) (S : N.Domain) : Prop :=
  ∀ u i j, Slice_d (M := N) S u i → Slice_d (M := N) S u j → i = j

theorem label_range (ek : Pe_d (M := U) (N := N) k)
    (eu : Extensional U) (en : Extensional N)
    {S s i : N.Domain} (dis : Disjoint N S) (hit : Slice_d (M := N) S s i)
    (hs : ∃ q, k q = s) (hS : ∃ q, k q = S) : ∃ q, k q = i := by
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨A, rfl⟩ := hS
  let ρ : Env U 2 := ⟨Fin.cases A (fun _ => t), fun _ => t⟩
  have label : Labelled_d (M := U) A t :=
    (labelled_sat_l eu ρ .newest (.bound 1)).mp
      ((ek _ (by simp -implicitDefEqProofs) ρ).mpr
        ((labelled_sat_l en (image_env_l k ρ) .newest (.bound 1)).mpr ⟨i, hit⟩))
  obtain ⟨q, hq⟩ := label
  let τ : Env U 3 := ⟨Fin.cases A (Fin.cases t (fun _ => q)), fun _ => t⟩
  have ok : Slice_d (M := N) (k A) (k t) (k q) :=
    (slice_sat_l en (image_env_l k τ) .newest (.bound 1) (.bound 2)).mp
      ((ek _ (by simp -implicitDefEqProofs) τ).mp
        ((slice_sat_l eu τ .newest (.bound 1) (.bound 2)).mpr hq))
  exact ⟨q, dis _ _ _ ok hit⟩

/-- External description of the target sup(σ“μ̄). -/
def SeedSup (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain)
    (μ : M.Domain) (s : N.Domain) : Prop :=
  ∀ x, N.mem x s ↔ ∃ y, image M N j μ y ∧ N.mem x y

theorem sup_range (ek : Pe_d (M := U) (N := N) k) (u₀ : U.Models KP) (en : Extensional N)
    {μ : M.Domain} {s : N.Domain} (sup : SeedSup M N j μ s)
    (seed : ∃ t, AtSeed M N j μ (k t)) : ∃ q, k q = s := by
  obtain ⟨t, ht⟩ := seed
  obtain ⟨q, hq⟩ := KP.exists_union u₀ t
  refine ⟨q, en.eq_of_same_members _ _ ?_⟩
  intro x
  rw [(union_iff ek _ _).mp hq x, sup x]
  exact exists_congr fun y => and_congr (ht y) Iff.rfl

/-- Clause (1) and the relevant parts of (2),(3) from Eₓ. We keep the
ambient index i unrestricted: it need not be in the range of σ. -/
def Coded (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain)
    (δ : M.Domain) (x : N.Domain) : Prop :=
  ∃ (μ S f : M.Domain) (η Y s i : N.Domain),
    M.mem μ δ ∧ Disjoint N (j S) ∧ Fn0_d (M := N) η Y (j f) ∧
    SeedSup M N j μ s ∧ Slice_d (M := N) (j S) s i ∧ Rd_entry_d (M := N) i x (j f)

section Countable
variable (e : Pe_d (M := M) (N := N) j) (n : N.Models KP)
    (C : M.Models ZFC) {ω δ V P R : M.Domain} (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P R P (Induced M N j P))
include hω lim rank carrier

/-- A support-covering condition is sufficient. We do not assume that
the full power set of μ is a countable tower condition. -/
theorem countable_seed {μ : M.Domain} (lt : M.mem μ δ) :
    ∃ q, AtSeed M N j μ (factor e n (ZFC.models_zf_l C) order g q) := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  let refs := Ct_carrier_d.refines_l I carrier
  obtain ⟨a, B, ha, hB, sub⟩ := ct_generic_support_l C hω lim rank carrier order g
    (ZF.v_ordinal_mem_l I Z rank lt)
  exact cut_seed e (elementary e n C hω rank refs order g)
    (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l C hω rank refs order g))) sub
    (constant e n Z order g μ) (seed e n Z order g ha hB)

/-- Decode one index from its stationary slice. -/
theorem countable_at {x : N.Domain} (c : Coded M N j δ x) :
    ∃ q, factor e n (ZFC.models_zf_l C) order g q = x := by
  let Z := ZFC.models_zf_l C
  let refs := Ct_carrier_d.refines_l (kp_pair_l (ZF.modelsKP Z)) carrier
  let U := ft_structure_l Z order g
  let k := factor e n Z order g
  have ek : Pe_d (M := U) (N := N) k := elementary e n C hω rank refs order g
  have u₀ := ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l C hω rank refs order g))
  obtain ⟨μ, S, f, η, Y, s, i, lt, dis, fn, sup, slice, edge⟩ := c
  have hs := sup_range ek u₀ n.1 sup (countable_seed e n C hω lim rank carrier order g lt)
  have hi := label_range ek u₀.1 n.1 dis slice hs (constant e n Z order g S)
  exact apply_range ek u₀.1 n.1 fn edge (constant e n Z order g f) hi

theorem countable_iso {X : M.Domain} {p : (ft_structure_l (ZFC.models_zf_l C) order g).Domain}
    (im : Ft_image_d (ZFC.models_zf_l C) order g X p)
    (codes : ∀ x, N.mem x (j X) → Coded M N j δ x) :
    IsoBelow (ft_structure_l (ZFC.models_zf_l C) order g) N p (j X)
      (factor e n (ZFC.models_zf_l C) order g) := by
  let refs := Ct_carrier_d.refines_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) carrier
  exact iso_of_range (elementary e n C hω rank refs order g)
    (ft_extensional_l C hω rank refs order g) n.1 (factor_image e n _ order g im)
    (fun x hx => countable_at e n C hω lim rank carrier order g (codes x hx))

end Countable

section Side
open UltimateL.Capture UltimateL.CountableCoding
universe d
variable {D : Type d} {ι : N.Domain → D} {δ : M.Domain}
    {W : Region D} {rank : D → Region D} {K : Family D}

/-- Correspondence between the ground tuple from Eₓ and the internal
objects read in the ambient structure. The inclusion ι allows the high
side forcing to live over a strictly larger underlying set. -/
structure Reading (N : Structure.{v}) (ι : N.Domain → D)
    (θ : N.Domain) (p : Program D N) where
  μ : N.Domain
  S : N.Domain
  f : N.Domain
  η : N.Domain
  Y : N.Domain
  val : p.O → N.Domain
  idx : p.I → N.Domain
  parameters : p.params (ι μ) ∧ p.params (ι S) ∧ p.params (ι f)
  below : N.mem μ θ
  ordinal : N.IsOrdinal μ
  points : ∀ x, N.mem x μ ↔ ∃ i, val i = x
  compare : ∀ i j, p.R.lt i j ↔ N.mem (val i) (val j)
  includeOrd : ∀ i, ι (val i) = p.ord i
  fn : Fn0_d (M := N) η Y f
  lists : ∀ i, Rd_entry_d (M := N) (idx i) (p.g i) f
  slices : ∀ s l, Slice_d (M := N) S s l ↔
    ∃ i a, idx i = l ∧ val a = s ∧ p.S i a

namespace Reading
variable {θ : N.Domain} {p : Program D N} (r : Reading N ι θ p)

theorem distinct : Function.Injective r.val := by
  intro i j h
  rcases p.R.total i j with eq | lt | gt
  · exact eq
  · have hh := (r.compare _ _).mp lt
    rw [h] at hh
    have bad : p.R.lt j j := (r.compare _ _).mpr hh
    exact (p.R.not_le bad (.inl rfl)).elim
  · have hh := (r.compare _ _).mp gt
    rw [h] at hh
    have bad : p.R.lt j j := (r.compare _ _).mpr hh
    exact (p.R.not_le bad (.inl rfl)).elim

theorem disjoint : Disjoint N r.S := by
  intro s i j h h'
  obtain ⟨a, b, rfl, rfl, hit⟩ := (r.slices _ _).mp h
  obtain ⟨c, u, rfl, eq, hit'⟩ := (r.slices _ _).mp h'
  cases r.distinct eq
  exact congrArg r.idx (p.disjoint _ _ _ hit hit')

/-- The external least upper bound agrees with the union of the trace,
including the case where the trace has a greatest element. -/
theorem union_sup {Z : Region D} {s : p.O} (h : p.R.IsSup (p.part Z) s) :
    ∀ x, N.mem x (r.val s) ↔ ∃ y, Z (ι y) ∧ N.mem y r.μ ∧ N.mem x y := by
  intro x
  have near (i) := (r.points _).mpr ⟨i, rfl⟩
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := (r.points x).mp (r.ordinal.transitive _ (near s) x hx)
    have lt := (r.compare _ _).mpr hx
    apply Classical.byContradiction
    intro miss
    apply p.R.not_le lt
    apply h.2
    intro b hb
    rcases p.R.total b a with eq | ba | ab
    · exact .inl eq
    · exact .inr ba
    · exact (miss ⟨r.val b, by rw [r.includeOrd]; exact hb, near b, (r.compare _ _).mp ab⟩).elim
  · rintro ⟨y, hy, yy, xy⟩
    obtain ⟨b, rfl⟩ := (r.points _).mp yy
    rw [r.includeOrd] at hy
    rcases h.1 b hy with eq | lt
    · exact eq ▸ xy
    · exact (r.ordinal.mem (near s)).transitive _ ((r.compare _ _).mp lt) x xy

end Reading

/-- Extract a code *from a hit*, not from an assumption about the range
of k. The equality between the generic trace and the hit condition uses
end extension in the original rank window. -/
theorem code_from_hit (e : Pe_d (M := M) (N := N) j)
    (ran : ∀ y, (∃ a, j a = y) ↔ unionOf K (ι y))
    (dir : directed W rank K) {Z : Region D} (hz : K Z)
    {p : Program D N} (r : Reading N ι (j δ) p) (fit : p.fits W rank Z)
    {i : p.I} (hit : p.hit Z i) : Coded M N j δ (p.g i) := by
  obtain ⟨s, sup, hs⟩ := hit
  have ext := union_endExt dir hz
  have name y (hy : p.params (ι y)) : ∃ a, j a = y := (ran y).mpr (ext.1 _ (fit.1 _ hy))
  obtain ⟨μ, mμ⟩ := name _ r.parameters.1
  obtain ⟨S, mS⟩ := name _ r.parameters.2.1
  obtain ⟨f, mf⟩ := name _ r.parameters.2.2
  refine ⟨μ, S, f, r.η, r.Y, r.val s, r.idx i,
    (mem_iff e μ δ).mpr (by rw [mμ]; exact r.below), by rw [mS]; exact r.disjoint,
    by rw [mf]; exact r.fn, ?_, ?_, by rw [mf]; exact r.lists i⟩
  · intro x
    rw [r.union_sup sup x]
    constructor
    · rintro ⟨y, hy, yy, xy⟩
      obtain ⟨b, rfl⟩ := (ran y).mpr (ext.1 _ hy)
      exact ⟨j b, ⟨b, (mem_iff e _ _).mpr (by rw [mμ]; exact yy), rfl⟩, xy⟩
    · rintro ⟨y, ⟨b, hb, rfl⟩, xy⟩
      have yμ : N.mem (j b) r.μ := mμ ▸ (mem_iff e b μ).mp hb
      obtain ⟨a, ha⟩ := (r.points _).mp yμ
      have low := fit.2 (ι (j b)) ⟨a, (r.includeOrd a).symm.trans (congrArg ι ha)⟩
      exact ⟨j b, ext.2 _ low ((ran _).mp ⟨b, rfl⟩), yμ, xy⟩
  · rw [mS]
    exact (r.slices _ _).mpr ⟨i, s, rfl, rfl, hs⟩

theorem code_from_generic (e : Pe_d (M := M) (N := N) j)
    (ran : ∀ y, (∃ a, j a = y) ↔ unionOf K (ι y))
    {ground : Family D → Prop} {P : Family D} (gen : generic W rank ground P K)
    (available : Program D N → Prop)
    (read : ∀ p, available p → Nonempty (Reading N ι (j δ) p))
    (x : N.Domain)
    (internal : ground (E W rank available x))
    (denseE : dense W rank P (E W rank available x)) :
    Coded M N j δ x := by
  obtain ⟨Z, hz, p, hp, fit, i, rfl, hit⟩ := gen.2.2 _ internal denseE
  obtain ⟨r⟩ := read p hp
  exact code_from_hit e ran gen.2.1 hz r fit hit


/-- Combined use of Lemma 2.12, the μ-chain construction, genericity and
stationary decoding. The existence of the internal ground dense set and
the input data of the measurable hull construction remain explicit. -/
theorem code_from_cover (e : Pe_d (M := M) (N := N) j)
    (ran : ∀ y, (∃ a, j a = y) ↔ unionOf K (ι y))
    (side : Covering.Presentation D) {ground : Family D → Prop}
    (gen : generic side.δ side.V ground side.conditions K)
    (available : Program D N → Prop)
    (read : ∀ p, available p → Nonempty (Reading N ι (j δ) p))
    (x : N.Domain) (hx : side.ambient (ι x))
    (internal : ground (E side.δ side.V available x))
    (prepare : ∀ Y, side.conditions Y → side.covers (ι x) Y →
      ∃ p, available p ∧ (∃ i, p.g i = x) ∧
        Nonempty (Preparation side.δ side.V side.conditions Y p)) :
    Coded M N j δ x :=
  code_from_generic e ran gen available read x internal
    (dense_of_cover side available x (ι x) hx prepare)

end Side
end UltimateL.Seed
