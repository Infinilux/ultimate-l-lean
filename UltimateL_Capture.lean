import Std

/-!
# Poveda §§2.6–2.9: traces, end extensions and generic unions

`U` is the ambient domain. Models in a generic extension need not themselves
be ground-model elements; they are predicates on `U`. Tower conditions and
names of antichains are elements of `U`. For a condition `p`, `support p`
represents its union, and `isMember p S` expresses that the set with extension
`S` belongs to `p`. The internal-model interpretation is in CaptureModel.

Throughout, the *stronger* condition comes first. No generic existence, rank
bounds, self-genericity or large-cardinal existence is postulated here.
-/

namespace UltimateL.Capture
universe u
variable {U : Type u}

abbrev Region (U : Type u) := U → Prop
abbrev Family (U : Type u) := Region U → Prop

def sub (X Y : Region U) : Prop := ∀ x, X x → Y x

def trace (X S : Region U) : Region U := fun x => X x ∧ S x

def join (X Y : Region U) : Region U := fun x => X x ∨ Y x

def unionOf (D : Family U) : Region U := fun x => ∃ X, D X ∧ X x

/-- `captures` here includes membership of the named condition in the model.
For a single arbitrary parameter the trace clause alone is the paper's
footnote 4. We use the stronger conjunction for antichain witnesses. -/
def captures (support : U → Region U) (isMember : U → Family U)
    (X : Region U) (p : U) : Prop :=
  X p ∧ isMember p (trace X (support p))

def meets (support : U → Region U) (isMember : U → Family U)
    (X A : Region U) : Prop :=
  ∃ p, A p ∧ captures support isMember X p

def selfGeneric (support : U → Region U) (isMember : U → Family U)
    (memberOf : U → Region U) (maximal X : Region U) : Prop :=
  ∀ A, maximal A → X A → ∃ p, memberOf A p ∧ captures support isMember X p

/-- The rank segment below sup(X ∩ δ), as a union of rank windows.
The identification with the cumulative hierarchy requires continuity. -/
def low (δ : Region U) (V : U → Region U) (X : Region U) : Region U :=
  fun x => ∃ β, X β ∧ δ β ∧ V β x

def endExt (δ : Region U) (V : U → Region U) (Y X : Region U) : Prop :=
  sub X Y ∧ ∀ x, low δ V X x → Y x → X x

def directed (δ : Region U) (V : U → Region U) (D : Family U) : Prop :=
  ∀ X, D X → ∀ Z, D Z → ∃ W, D W ∧ endExt δ V W X ∧ endExt δ V W Z

theorem sub.refl (X : Region U) : sub X X := fun _ hx => hx

theorem sub.trans {X Y Z : Region U} (h : sub X Y) (i : sub Y Z) : sub X Z :=
  fun x hx => i x (h x hx)

theorem sub.antisymm {X Y : Region U} (h : sub X Y) (i : sub Y X) : X = Y :=
  funext fun x => propext ⟨h x, i x⟩

theorem trace_eq {X Y S : Region U}
    (h : ∀ x, S x → (X x ↔ Y x)) : trace X S = trace Y S := by
  funext x
  exact propext ⟨fun hx => ⟨(h x hx.2).mp hx.1, hx.2⟩,
    fun hy => ⟨(h x hy.2).mpr hy.1, hy.2⟩⟩

variable {δ : Region U} {V : U → Region U} {X Y Z : Region U}

theorem low_mono (h : sub X Y) : sub (low δ V X) (low δ V Y) := by
  rintro x ⟨β, hx, hd, hv⟩
  exact ⟨β, h β hx, hd, hv⟩

theorem low_trace {B : Region U} (hδ : sub δ B) :
    low δ V (trace X B) = low δ V X := by
  apply sub.antisymm (low_mono (fun _ hx => hx.1))
  rintro x ⟨β, hx, hd, hv⟩
  exact ⟨β, ⟨hx, hδ β hd⟩, hd, hv⟩

theorem endExt.refl (δ : Region U) (V : U → Region U) (X : Region U) :
    endExt δ V X X := ⟨sub.refl X, fun _ _ h => h⟩

theorem endExt.trans (h : endExt δ V Z Y) (i : endExt δ V Y X) :
    endExt δ V Z X :=
  ⟨i.1.trans h.1, fun x hx hz => i.2 x hx (h.2 x (low_mono i.1 x hx) hz)⟩

theorem endExt.antisymm (h : endExt δ V Y X) (i : endExt δ V X Y) : Y = X :=
  i.1.antisymm h.1

/-- Lemma 2.6 (order preservation). -/
theorem endExt.restrict (h : endExt δ V Y X) (B : Region U) :
    endExt δ V (trace Y B) (trace X B) := by
  constructor
  · exact fun x hx => ⟨h.1 x hx.1, hx.2⟩
  · exact fun x hx hy => ⟨h.2 x (low_mono (fun _ t => t.1) x hx) hy.1, hy.2⟩

/-- Claim 2.6.2: exactness of a Skolem hull's trace gives an end extension. -/
theorem endExt.of_exact_trace {B : Region U}
    (hδ : sub δ B) (hbelow : sub (low δ V X) B)
    (hXY : sub X Y) (hZ : endExt δ V Z (trace X B))
    (hexact : trace Y B = Z) : endExt δ V Y X := by
  refine ⟨hXY, ?_⟩
  intro x hx hy
  have hL : low δ V (trace X B) x := by rw [low_trace hδ]; exact hx
  have hz : Z x := hexact ▸ (show trace Y B x from ⟨hy, hbelow x hx⟩)
  exact (hZ.2 x hL hz).1

theorem sub_unionOf {D : Family U} (h : D X) : sub X (unionOf D) :=
  fun _ hx => ⟨X, h, hx⟩

/-- The order part of Lemma 2.7, also valid for arbitrarily large filters.
The common extension is W, not Z (cf. the penultimate inference on p. 5). -/
theorem union_endExt {D : Family U} (hD : directed δ V D) (hX : D X) :
    endExt δ V (unionOf D) X := by
  refine ⟨sub_unionOf hX, ?_⟩
  rintro x hlow ⟨Z, hZ, hz⟩
  obtain ⟨W, _, hxw, hzw⟩ := hD X hX Z hZ
  exact hxw.2 x hlow (hzw.1 x hz)

/-- Every finite tuple of union elements lies in one common condition. -/
theorem finite_in_one {D : Family U} (hD : directed δ V D)
    (hne : ∃ X, D X) {n : Nat} (a : Fin n → U)
    (ha : ∀ i, unionOf D (a i)) :
    ∃ X, D X ∧ ∀ i, X (a i) := by
  induction n with
  | zero =>
    obtain ⟨X, hx⟩ := hne
    exact ⟨X, hx, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨X, hX, h0⟩ := ha 0
    obtain ⟨Y, hY, ht⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    obtain ⟨W, hW, hwx, hwy⟩ := hD X hX Y hY
    exact ⟨W, hW, Fin.cases (hwx.1 _ h0) (fun i => hwy.1 _ (ht i))⟩

variable {support : U → Region U} {isMember : U → Family U}

/-- Once the support is below the old cutoff, no end extension can change
the trace determining capture. Membership of the witness persists too. -/
theorem captures.of_endExt {p : U} (hp : captures support isMember X p)
    (h : endExt δ V Y X) (hb : sub (support p) (low δ V X)) :
    captures support isMember Y p := by
  refine ⟨h.1 _ hp.1, ?_⟩
  have eq : trace Y (support p) = trace X (support p) :=
    trace_eq fun x hx => ⟨h.2 x (hb x hx), h.1 x⟩
  rw [eq]
  exact hp.2

theorem captures.restrict {p : U} {B : Region U}
    (hp : captures support isMember X p) (hB : B p) (hb : sub (support p) B) :
    captures support isMember (trace X B) p := by
  refine ⟨⟨hp.1, hB⟩, ?_⟩
  have eq : trace (trace X B) (support p) = trace X (support p) :=
    trace_eq fun x hx => ⟨And.left, fun t => ⟨t, hb x hx⟩⟩
  rw [eq]
  exact hp.2

/-- Trace transfer for the second hull argument in Claim 2.8.2. -/
theorem captures.of_trace {p : U} {B : Region U}
    (hp : captures support isMember X p) (hB : B p) (hb : sub (support p) B)
    (eq : trace Y B = trace X B) : captures support isMember Y p := by
  have same (x : U) (hx : B x) : Y x ↔ X x := by
    have hf : trace Y B x ↔ trace X B x := Iff.of_eq (congrFun eq x)
    exact ⟨fun hy => (hf.mp ⟨hy, hx⟩).1, fun ht => (hf.mpr ⟨ht, hx⟩).1⟩
  refine ⟨(same p hB).mpr hp.1, ?_⟩
  rw [trace_eq (S := support p) (fun x hx => same x (hb x hx))]
  exact hp.2

def compatible (δ : Region U) (V : U → Region U) (P : Family U)
    (X Y : Region U) : Prop :=
  ∃ W, P W ∧ endExt δ V W X ∧ endExt δ V W Y

def dense (δ : Region U) (V : U → Region U) (P D : Family U) : Prop :=
  ∀ X, P X → ∃ Y, P Y ∧ endExt δ V Y X ∧ D Y

/-- Use a specified collection of ground dense sets, not every external
subset of the forcing, which would be too strong in a generic extension. -/
def generic (δ : Region U) (V : U → Region U)
    (ground : Family U → Prop) (P K : Family U) : Prop :=
  (∀ X, K X → P X) ∧ directed δ V K ∧
  ∀ D, ground D → dense δ V P D → ∃ X, K X ∧ D X

/-- A family dense below X can be made globally dense by adjoining the
conditions that are incompatible with X. -/
def globalize (δ : Region U) (V : U → Region U) (P : Family U)
    (X : Region U) (D : Family U) : Family U :=
  fun Z => P Z ∧ (¬ compatible δ V P X Z ∨ (endExt δ V Z X ∧ D Z))

theorem dense_globalize {P D : Family U}
    (h : ∀ Z, P Z → endExt δ V Z X → ∃ Y, P Y ∧ endExt δ V Y Z ∧ D Y) :
    dense δ V P (globalize δ V P X D) := by
  intro Z hz
  by_cases hc : compatible δ V P X Z
  · obtain ⟨W, hw, wx, wz⟩ := hc
    obtain ⟨Y, hy, yw, dy⟩ := h W hw wx
    exact ⟨Y, hy, yw.trans wz, hy, Or.inr ⟨yw.trans wx, dy⟩⟩
  · exact ⟨Z, hz, endExt.refl _ _ _, hz, Or.inl hc⟩

theorem generic.meet_below {P K D : Family U} {ground : Family U → Prop}
    (g : generic δ V ground P K) (hx : K X)
    (hg : ground (globalize δ V P X D))
    (h : ∀ Z, P Z → endExt δ V Z X → ∃ Y, P Y ∧ endExt δ V Y Z ∧ D Y) :
    ∃ Y, K Y ∧ endExt δ V Y X ∧ D Y := by
  obtain ⟨Y, ky, _, hy⟩ := g.2.2 _ hg (dense_globalize h)
  obtain ⟨W, kw, wx, wy⟩ := g.2.1 X hx Y ky
  exact ⟨Y, ky, hy.resolve_left (fun no => no ⟨W, g.1 W kw, wx, wy⟩)⟩

/-- Corollary 2.9. The density below X and persistence in the full union
are proved, not included in the definition of self-genericity. `extend`
is the conclusion of Lemma 2.8, proved under explicit hypotheses in
CaptureClub. `bound` is the rank estimate for a named tower condition. -/
theorem corollary_2_9 {P K : Family U} {ground : Family U → Prop}
    {memberOf : U → Region U} {maximal : Region U}
    (g : generic δ V ground P K)
    (groundSets : ∀ A, maximal A → ∀ X, P X → X A →
      ground (globalize δ V P X (fun Y => meets support isMember Y (memberOf A))))
    (extend : ∀ A, maximal A → ∀ X, P X → X A →
      ∃ Y, P Y ∧ endExt δ V Y X ∧ meets support isMember Y (memberOf A))
    (bound : ∀ A, maximal A → ∀ p, memberOf A p → ∀ X, P X → X p →
      sub (support p) (low δ V X)) :
    selfGeneric support isMember memberOf maximal (unionOf K) := by
  rintro A hA ⟨X, kx, xa⟩
  obtain ⟨Y, ky, _, p, hp, hc⟩ :=
    g.meet_below kx (groundSets A hA X (g.1 X kx) xa)
      (fun Z hz zx => extend A hA Z hz (zx.1 _ xa))
  exact ⟨p, hp, hc.of_endExt (union_endExt g.2.1 ky)
    (bound A hA p hp Y (g.1 Y ky) hc.1)⟩

end UltimateL.Capture
