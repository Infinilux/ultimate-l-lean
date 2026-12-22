import UltimateL_PrelimZFC
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-!
# Poveda 2.1, 2.3: the actual collapse and the induced predicate on conditions

Both π and its inverse σ are set-coded graphs in the ground model, not
postulated outer functions. The preservation theorem works for the expanded
language by transporting the relation ◁ to the transitive collapse.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {A X B Y π σ p P p' P' a b a' b' x : M.Domain}

/-- The restriction of membership to X is extensional. A difference between
two sets in X is witnessed in X by the Tarski–Vaught test. -/
theorem Elem.mc_ext (h : Elem M r A X) (he : Extensional M)
    (tr : M.TransitiveSet A) : Mc_ext_d X := by
  have inc (s t : M.Domain) (hs : M.mem s X) (ht : M.mem t X)
      (hsub : ∀ z, M.mem z X → M.mem z s → M.mem z t) : Sub M s t := by
    intro z hz
    apply Classical.byContradiction
    intro hn
    let φ : Form 3 := .conj (.mem 0 1) (.neg (.mem 0 2))
    let v : Fin 2 → M.Domain := push s (fun _ => t)
    have hv : ∀ i, M.mem (v i) X := push_mem hs (fun _ => ht)
    have read (u : M.Domain) : Sat M r A φ (push u v) ↔ M.mem u s ∧ ¬ M.mem u t := by
      simp only [φ, Sat]
      rfl
    obtain ⟨w, hw, hsat⟩ := (tarskiVaught M r A X h.1).mp h φ v hv
      ⟨z, tr s (h.1 s hs) z hz, (read z).mpr ⟨hz, hn⟩⟩
    obtain ⟨hws, hwt⟩ := (read w).mp hsat
    exact hwt (hsub w hw hws)
  intro s hs t ht same
  exact (inc s t hs ht (fun z hz => (same z hz).mp)).antisymm
    (inc t s ht hs (fun z hz => (same z hz).mpr)) he

/-- Notation 2.3: π : X → B is the Mostowski collapse, σ : B → X its inverse. -/
structure Collapse (M : Structure.{u}) (X B π σ : M.Domain) : Prop where
  transitive : M.TransitiveSet B
  iso : Mc_iso_d X B π
  inverse : Fn0_d B X σ
  converse : ∀ b a, Rd_entry_d b a σ ↔ Rd_entry_d a b π

/-- No external well-foundedness of M is necessary for this internal construction. -/
theorem Elem.collapse (h : Elem M r A X) (zf : M.Models ZF)
    (tr : M.TransitiveSet A) : ∃ B π σ, Collapse M X B π σ := by
  have kp := ZF.modelsKP zf
  obtain ⟨B, π, trans, iso, _⟩ := mc_collapse_l (ZF.models_kpi_l zf) (h.mc_ext zf.1 tr)
  obtain ⟨σ, inv, graph⟩ := ZF.exists_inverseBijectionWithPairs zf (kp_pair_l kp)
    (iso.bijection_l kp)
  exact ⟨B, π, σ, trans, iso, fn0_of_function_l kp inv.1.1, graph⟩

theorem Collapse.image_eq (c : Collapse M X B π σ)
    (p₁ : Rd_entry_d a a' π) (p₂ : Rd_entry_d a b' π) : a' = b' :=
  c.iso.function.2.2 a (c.iso.function.bound_l p₁).1 a' (c.iso.function.bound_l p₁).2
    b' (c.iso.function.bound_l p₂).2 p₁ p₂

theorem Collapse.inverse_eq (c : Collapse M X B π σ)
    (s₁ : Rd_entry_d a' a σ) (s₂ : Rd_entry_d a' b σ) : a = b :=
  c.iso.injective _ _ _ ((c.converse _ _).mp s₁) ((c.converse _ _).mp s₂)

theorem Collapse.inverse_mem (c : Collapse M X B π σ)
    (sa : Rd_entry_d a' a σ) (sb : Rd_entry_d b' b σ) : M.mem a' b' ↔ M.mem a b :=
  (c.iso.member _ _ _ _ ((c.converse _ _).mp sa) ((c.converse _ _).mp sb)).symm

/-- σ “ π(a) = a ∩ X, as an equality of membership predicates. -/
theorem Collapse.inverse_image (c : Collapse M X B π σ)
    (pa : Rd_entry_d a a' π) (x : M.Domain) :
    (∃ y, M.mem y a' ∧ Rd_entry_d y x σ) ↔ M.mem x X ∧ M.mem x a := by
  constructor
  · rintro ⟨y, hy, sy⟩
    exact ⟨(c.inverse.bound_l sy).2, (c.inverse_mem sy ((c.converse _ _).mpr pa)).mp hy⟩
  · rintro ⟨hx, hxa⟩
    obtain ⟨y, _, py⟩ := c.iso.function.2.1 x hx
    exact ⟨y, (c.iso.member _ _ _ _ py pa).mp hxa, (c.converse _ _).mpr py⟩

theorem Collapse.fixed (c : Collapse M X B π σ) (zf : M.Models ZF)
    (tr : M.TransitiveSet A) (ax : Sub M A X) (sub : Sub M a A)
    (pa : Rd_entry_d a a' π) : a = a' :=
  mc_fixed_subset_l (ZF.models_kpi_l zf) tr ax sub
    (c.iso.toMc_map_d.canonical_l (ZF.models_kpi_l zf) c.transitive pa)

/-- The relation on the collapse is the transport of ◁, not in general
the restriction of ◁ from the ground universe. -/
def CollapsedRel (M : Structure.{u}) (r : M.Domain → M.Domain → Prop)
    (π a' b' : M.Domain) : Prop :=
  ∃ a b, Rd_entry_d a a' π ∧ Rd_entry_d b b' π ∧ r a b

theorem Collapse.rel (c : Collapse M X B π σ)
    (pa : Rd_entry_d a a' π) (pb : Rd_entry_d b b' π) :
    r a b ↔ CollapsedRel M r π a' b' := by
  refine ⟨fun h => ⟨a, b, pa, pb, h⟩, ?_⟩
  rintro ⟨u, v, hu, hv, h⟩
  cases c.iso.injective _ _ _ pa hu
  cases c.iso.injective _ _ _ pb hv
  exact h

/-- Transport every finite formula, including quantifiers in both directions. -/
theorem Collapse.sat (c : Collapse M X B π σ) (r : M.Domain → M.Domain → Prop)
    {n : Nat} (φ : Form n) (v w : Fin n → M.Domain)
    (images : ∀ i, Rd_entry_d (v i) (w i) π) :
    Sat M r X φ v ↔ Sat M (CollapsedRel M r π) B φ w := by
  induction φ with
  | eq i j =>
    simp only [Sat]
    constructor
    · intro e
      exact c.image_eq (images i) (e.symm ▸ images j)
    · intro e
      exact c.iso.injective _ _ _ (images i) (e.symm ▸ images j)
  | mem i j =>
    simp only [Sat]
    exact c.iso.member _ _ _ _ (images i) (images j)
  | rel i j =>
    simp only [Sat]
    exact c.rel (images i) (images j)
  | neg φ ih => simp only [Sat, ih v w images]
  | conj φ ψ ih jh => simp only [Sat, ih v w images, jh v w images]
  | ex φ ih =>
    have step (u t : M.Domain) (h : Rd_entry_d u t π) :
        Sat M r X φ (push u v) ↔ Sat M (CollapsedRel M r π) B φ (push t w) := by
      apply ih
      intro i
      refine Fin.cases h (fun j => ?_) i
      rw [push_succ, push_succ]
      exact images j
    rw [Sat, Sat]
    constructor
    · rintro ⟨u, hu, hs⟩
      obtain ⟨t, ht, hut⟩ := c.iso.function.2.1 u hu
      exact ⟨t, ht, (step u t hut).mp hs⟩
    · rintro ⟨t, ht, hs⟩
      obtain ⟨u, hut⟩ := c.iso.onto t ht
      exact ⟨u, (c.iso.function.bound_l hut).1, (step u t hut).mpr hs⟩

/-- Transfer from the ambient algebra, through X, all the way to its collapse. -/
theorem Collapse.sat_ambient (c : Collapse M X B π σ) (h : Elem M r A X)
    {n : Nat} (φ : Form n) (v w : Fin n → M.Domain)
    (images : ∀ i, Rd_entry_d (v i) (w i) π) :
    Sat M r A φ v ↔ Sat M (CollapsedRel M r π) B φ w :=
  (h.2 φ v (fun i => (c.iso.function.bound_l (images i)).1)).symm.trans (c.sat r φ v w images)

/-- §2.1: the induced local predicate. Y is the capturing structure and
may be different from the model X that is collapsed. -/
def Induced (M : Structure.{u}) (Y P' σ p' : M.Domain) : Prop :=
  M.mem p' P' ∧ ∃ p, Rd_entry_d p' p σ ∧ Captures M Y p

/-- Paper p. 3, footnote 6, including its converse. Genericity itself
requires the subsequent capture lemmas. -/
theorem Collapse.induced_iff (c : Collapse M X B π σ) (pp : Rd_entry_d p p' π)
    (pP : Rd_entry_d P P' π) : Induced M Y P' σ p' ↔ M.mem p P ∧ Captures M Y p := by
  have sp := (c.converse _ _).mpr pp
  constructor
  · rintro ⟨h, q, sq, hq⟩
    cases c.inverse_eq sp sq
    exact ⟨(c.iso.member _ _ _ _ pp pP).mpr h, hq⟩
  · rintro ⟨hp, hcap⟩
    exact ⟨(c.iso.member _ _ _ _ pp pP).mp hp, p, sp, hcap⟩

/-- For a domain condition a, the seed used in §2.1 is σ “ ⋃ā.
It is important to take the union *before* the direct image. -/
def Seed (M : Structure.{u}) (σ a' t : M.Domain) : Prop :=
  ∀ x, M.mem x t ↔ ∃ y, (∃ z, M.mem z a' ∧ M.mem y z) ∧ Rd_entry_d y x σ

theorem Collapse.inverse_union (c : Collapse M X B π σ) (h : Elem M r A X)
    (tr : M.TransitiveSet A) (pa : Rd_entry_d a a' π) (x : M.Domain) :
    (∃ y, (∃ z, M.mem z a' ∧ M.mem y z) ∧ Rd_entry_d y x σ) ↔
      M.mem x X ∧ ∃ u, M.mem u a ∧ M.mem x u := by
  constructor
  · rintro ⟨y, ⟨z, hz, hy⟩, sy⟩
    have hzB := c.transitive a' (c.iso.function.bound_l pa).2 z hz
    obtain ⟨u, pu⟩ := c.iso.onto z hzB
    exact ⟨(c.inverse.bound_l sy).2, u, (c.iso.member _ _ _ _ pu pa).mpr hz,
      (c.inverse_mem sy ((c.converse _ _).mpr pu)).mp hy⟩
  · rintro ⟨hx, u, hua, hxu⟩
    have ha := (c.iso.function.bound_l pa).1
    let φ : Form 3 := .conj (.mem 0 1) (.mem 2 0)
    let v : Fin 2 → M.Domain := push a (fun _ => x)
    have hv : ∀ i, M.mem (v i) X := push_mem ha (fun _ => hx)
    have read (w : M.Domain) : Sat M r A φ (push w v) ↔ M.mem w a ∧ M.mem x w := by
      simp only [φ, Sat]
      rfl
    obtain ⟨w, hw, hs⟩ := (tarskiVaught M r A X h.1).mp h φ v hv
      ⟨u, tr a (h.1 a ha) u hua, (read u).mpr ⟨hua, hxu⟩⟩
    obtain ⟨hwa, hxw⟩ := (read w).mp hs
    obtain ⟨z, _, pw⟩ := c.iso.function.2.1 w hw
    obtain ⟨y, _, px⟩ := c.iso.function.2.1 x hx
    exact ⟨y, ⟨z, (c.iso.member _ _ _ _ pw pa).mp hwa,
      (c.iso.member _ _ _ _ px pw).mp hxw⟩, (c.converse _ _).mpr px⟩

theorem Collapse.seed_iff_trace (c : Collapse M X B π σ) (h : Elem M r A X)
    (tr : M.TransitiveSet A) (pa : Rd_entry_d a a' π) {D t} (hd : Support M a D) :
    Seed M σ a' t ↔ Trace M X D t := by
  have eq (x : M.Domain) := (c.inverse_union h tr pa x).trans (and_congr Iff.rfl (hd x).symm)
  exact ⟨fun hs x => (hs x).trans (eq x), fun ht x => (ht x).trans (eq x).symm⟩

/-- Actual domain membership of the seed follows from capture, not from
a postulated evaluation map. -/
theorem Collapse.seed_mem (c : Collapse M X B π σ) (h : Elem M r A X)
    (tr : M.TransitiveSet A) (pa : Rd_entry_d a a' π) (cap : Captures M X a) :
    ∃ t, Seed M σ a' t ∧ M.mem t a := by
  obtain ⟨D, t, hd, ht, hm⟩ := cap
  exact ⟨t, (c.seed_iff_trace h tr pa hd).mpr ht, hm⟩

/-- The Los set from (2) may be taken as the domain of f. In that case
the value of f at the seed satisfies the same pointwise assertion. -/
theorem Collapse.seed_value (c : Collapse M X B π σ) (h : Elem M r A X)
    (tr : M.TransitiveSet A) (pa : Rd_entry_d a a' π) (cap : Captures M X a)
    {W f : M.Domain} (fn : Fn0_d a W f) {Good : M.Domain → Prop}
    (good : ∀ t, M.mem t a → ∀ v, Rd_entry_d t v f → Good v) :
    ∃ t v, Seed M σ a' t ∧ M.mem t a ∧ Rd_entry_d t v f ∧ Good v := by
  obtain ⟨t, seed, tm⟩ := c.seed_mem h tr pa cap
  obtain ⟨v, _, tv⟩ := fn.2.1 t tm
  exact ⟨t, v, seed, tm, tv, good t tm v tv⟩

end UltimateL.Prelim
