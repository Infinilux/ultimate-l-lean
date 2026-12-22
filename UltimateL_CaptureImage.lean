import UltimateL_CaptureClub

/-!
# Poveda 2.8.1: pointwise images of small sets

We use the actual first-order language of YesMetaZFC, with the canonical
Kuratowski coding in both models. A function j between model domains is
elementary on all standard source formulas. The target need not be presented
as a subtype of the source.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ B E a : M.Domain} {j : M.Domain → N.Domain}

def Elementary (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain) : Prop :=
  ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed →
    ∀ (ρ : Env M n) (τ : Env N n), (∀ i, τ.bound i = j (ρ.bound i)) →
    (Formula.satisfies τ φ ↔ Formula.satisfies ρ φ)

namespace Elementary

variable (el : Elementary M N j)
include el

private def moveEnv {n : Nat} (j : M.Domain → N.Domain) (ρ : Env M n) : Env N n :=
  ⟨fun i => j (ρ.bound i), fun i => j (ρ.free i)⟩

theorem mem (x y : M.Domain) : N.mem (j x) (j y) ↔ M.mem x y := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  let τ : Env N 2 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  exact (Formula.satisfies_mem_iff τ (.bound 0) (.bound 1)).symm.trans
    ((el φ (by exact ⟨rfl,rfl⟩) ρ τ (fun _ => rfl)).trans
      (Formula.satisfies_mem_iff ρ (.bound 0) (.bound 1)))

variable (K : M.Models KP) (L : N.Models KP)
local notation "I₀" => kp_pair_l K
local notation "J₀" => kp_pair_l L

theorem entry (x y g : M.Domain) :
    N.PairMember J₀ (j x) (j y) (j g) ↔ M.PairMember I₀ x y g := by
  let ρ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => g)), fun _ => g⟩
  let τ : Env N 3 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 3 :=
    Formula.orderedPairMem kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have fc : φ.FreeClosed := Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_orderedPairMem_iff J₀ τ ..).symm.trans
    ((el φ fc ρ τ (fun _ => rfl)).trans (Formula.satisfies_orderedPairMem_iff I₀ ρ ..))

theorem injection {g m ν : M.Domain} (inj : M.IsSetInjectionFromTo I₀ g m ν) :
    N.IsSetInjectionFromTo J₀ (j g) (j m) (j ν) := by
  let ρ : Env M 3 := ⟨Fin.cases g (Fin.cases m (fun _ => ν)), fun _ => ν⟩
  let τ : Env N 3 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 3 :=
    Formula.isInjectionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have fc : φ.FreeClosed := Formula.isInjectionFromTo_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_isInjectionFromTo_iff J₀ L.1 τ ..).mp
    ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((Formula.satisfies_isInjectionFromTo_iff I₀ K.1 ρ ..).mpr inj))

theorem range (y g : M.Domain) :
    (∃ z, N.PairMember J₀ z (j y) (j g)) ↔ ∃ x, M.PairMember I₀ x y g := by
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => g), fun _ => g⟩
  let τ : Env N 2 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 3 :=
    Formula.orderedPairMem kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have fc : φ.FreeClosed := Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl
  have eq := el (.existsE φ) fc ρ τ (fun _ => rfl)
  rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff] at eq
  exact (exists_congr (fun x => (Formula.satisfies_orderedPairMem_iff J₀ (τ.push x)
    (.bound 0) (.bound 1) (.bound 2)).symm)).trans
    (eq.trans (exists_congr (fun x => Formula.satisfies_orderedPairMem_iff I₀ (ρ.push x)
        (.bound 0) (.bound 1) (.bound 2))))

theorem predense {V : M.Domain} (h : TowerPredense I₀ k ω V E) :
    TowerPredense J₀ k (j ω) (j V) (j E) := by
  let ρ : Env M 3 := ⟨Fin.cases ω (Fin.cases V (fun _ => E)), fun _ => E⟩
  let τ : Env N 3 := moveEnv (M := M) (N := N) j ρ
  cases k with
  | full =>
    let φ : Formula 1 3 :=
      ft_predense_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
    have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
    exact (ft_predense_sat_l J₀ L.1 τ ..).mp ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((ft_predense_sat_l I₀ K.1 ρ ..).mpr h))
  | countable =>
    let φ : Formula 1 3 :=
      ct_predense_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
    have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
    exact (ct_predense_sat_l J₀ L.1 τ ..).mp ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((ct_predense_sat_l I₀ K.1 ρ ..).mpr h))

include L in
/-- j[m] = j(m) for small m. Initiality is needed only below κ, not
on κ itself, and m need not have any special transitivity property. -/
theorem small_image (Z : M.Models ZF) (ord : M.IsOrdinal κ) (above : M.mem ω κ)
    (initial : ∀ ν, M.mem ν κ → ∀ z, N.mem z (j ν) → ∃ y, j y = z)
    {m : M.Domain} (h : Small I₀ k ω κ m) (p : N.Domain) :
    N.mem p (j m) ↔ ∃ x, M.mem x m ∧ j x = p := by
  constructor
  · intro hp
    obtain ⟨ν, hn, g, inj⟩ := h.has_bound Z ord above
    have moved := el.injection K L inj
    obtain ⟨z, hz, edge⟩ := moved.1.2.2 _ hp
    obtain ⟨y, rfl⟩ := initial ν hn z hz
    obtain ⟨x, hx⟩ := (el.range K L y g).mp ⟨p, edge⟩
    exact ⟨x, inj.1.input_mem_of_pairMember hx,
      moved.2 _ _ _ ((el.entry K L x y g).mpr hx) edge⟩
  · rintro ⟨x, hx, rfl⟩
    exact (el.mem x m).mpr hx

theorem omega (hw : M.IsOmega ω) : N.IsOmega (j ω) := by
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let τ : Env N 1 := moveEnv (M := M) (N := N) j ρ
  exact (Formula.satisfies_isOmega_iff τ (.bound 0)).mp
    ((el _ (Formula.isOmega_freeClosed _ rfl) ρ τ (fun _ => rfl)).mpr
    ((Formula.satisfies_isOmega_iff ρ (.bound 0)).mpr hw))

theorem regular (reg : M.IsRegularCardinal I₀ κ) : N.IsRegularCardinal J₀ (j κ) := by
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let τ : Env N 1 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 1 := Formula.isRegularCardinal kpair_convention_l (.bound 0)
  have fc : φ.FreeClosed := Formula.isRegularCardinal_freeClosed _ _ rfl
  exact (Formula.satisfies_isRegularCardinal_iff J₀ L.1 τ (.bound 0)).mp
    ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((Formula.satisfies_isRegularCardinal_iff I₀ K.1 ρ (.bound 0)).mpr reg))

theorem strongLimit (strong : M.IsStrongLimitCardinal I₀ κ) :
    N.IsStrongLimitCardinal J₀ (j κ) := by
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let τ : Env N 1 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 1 := Formula.isStrongLimitCardinal kpair_convention_l (.bound 0)
  have fc : φ.FreeClosed := Formula.isStrongLimitCardinal_freeClosed _ _ rfl
  exact (Formula.satisfies_isStrongLimitCardinal_iff J₀ L.1 τ (.bound 0)).mp
    ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((Formula.satisfies_isStrongLimitCardinal_iff I₀ K.1 ρ (.bound 0)).mpr strong))

theorem rank {V : M.Domain} (vr : V_d I₀ κ V) : V_d J₀ (j κ) (j V) := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => V), fun _ => κ⟩
  let τ : Env N 2 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 2 := v_m kpair_convention_l (.bound 0) (.bound 1)
  have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  exact (v_sat_l J₀ L.1 τ ..).mp ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((v_sat_l I₀ K.1 ρ ..).mpr vr))

theorem sub {x y : M.Domain} (sub : Sub M x y) : Sub N (j x) (j y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  let τ : Env N 2 := moveEnv (M := M) (N := N) j ρ
  let φ : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
  have fc : φ.FreeClosed := by exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))
  exact (Formula.satisfies_subset_iff τ (.bound 0) (.bound 1)).mp
    ((el φ fc ρ τ (fun _ => rfl)).mpr
      ((Formula.satisfies_subset_iff ρ (.bound 0) (.bound 1)).mpr sub))

end Elementary

/-- `back` presents the target as a transitive substructure of the source.
It is the inclusion map, not the large cardinal embedding j. -/
structure TransitiveCopy (N : Structure.{v}) (M : Structure.{u})
    (back : N.Domain → M.Domain) : Prop where
  inj : Function.Injective back
  mem : ∀ x y, M.mem (back x) (back y) ↔ N.mem x y
  down : ∀ y x, M.mem x (back y) → ∃ z, back z = x

namespace TransitiveCopy
variable {back : N.Domain → M.Domain} (inc : TransitiveCopy N M back)
include inc

theorem at_mem {y : N.Domain} {x : M.Domain} (h : M.mem x (back y)) :
    ∃ z, N.mem z y ∧ back z = x := by
  obtain ⟨z, rfl⟩ := inc.down y x h
  exact ⟨z, (inc.mem z y).mp h, rfl⟩

theorem initial {K : N.Models KP} {f B₀ R₀ κ₀ : N.Domain}
    (rank : V_d (kp_pair_l K) κ₀ R₀)
    (bk : back κ₀ = κ)
    (restrict : ∀ x y, N.PairMember (kp_pair_l K) x y f ↔ N.mem x B₀ ∧ j (back x) = y)
    (fixed : ∀ x, N.mem x R₀ → N.PairMember (kp_pair_l K) x x f)
    (Z : N.Models ZF) :
    ∀ ν, M.mem ν κ → ∀ z, N.mem z (j ν) → ∃ y, j y = z := by
  intro ν hν z hz
  obtain ⟨v, vk, rfl⟩ := inc.at_mem (y := κ₀) (bk.symm ▸ hν)
  have vv := ((restrict v v).mp (fixed v (ZF.v_ordinal_mem_l (kp_pair_l K) Z rank vk))).2
  have zk := (v_ordinal_l (kp_pair_l K) rank).transitive v vk z (vv ▸ hz)
  exact ⟨back z, ((restrict z z).mp
    (fixed z (ZF.v_ordinal_mem_l (kp_pair_l K) Z rank zk))).2⟩

end TransitiveCopy

/-- A single formula with a finite list of parameters defines the local
extension property, in each model separately. This is an explicit coding
obligation, not a built-in transfer or elementarity assertion for Good. -/
def DefinesGood {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (k : Kind) (ω κ : M.Domain)
    (r : M.Domain → M.Domain → Prop) (B E : M.Domain)
    {n : Nat} (φ : Formula 1 (n+1)) (p : Fin n → M.Domain) : Prop :=
  ∀ m, Formula.satisfies (⟨push m p, fun _ => m⟩ : Env M (n+1)) φ ↔
    Good I k ω κ r B E m

section Transfer
variable {back : N.Domain → M.Domain}
    {r : M.Domain → M.Domain → Prop} {s : N.Domain → N.Domain → Prop}
    {K : M.Models KP} {L : N.Models KP}

local notation "I₀" => kp_pair_l K
local notation "J₀" => kp_pair_l L

theorem good_image (el : Elementary M N j)
    {n : Nat} {φ : Formula 1 (n+1)} {p : Fin n → M.Domain}
    (fc : φ.FreeClosed) (source : DefinesGood I₀ k ω κ r B E φ p)
    (target : DefinesGood J₀ k (j ω) (j κ) s (j B) (j E) φ (fun i => j (p i)))
    (m : M.Domain) : Good J₀ k (j ω) (j κ) s (j B) (j E) (j m) ↔ Good I₀ k ω κ r B E m := by
  refine (target (j m)).symm.trans (Iff.trans ?_ (source m))
  apply el φ fc
  intro i
  refine Fin.cases rfl (fun t => ?_) i
  change push (j m) (fun i => j (p i)) t.succ = j (push m p t.succ)
  rw [push_succ, push_succ]

/-- This is the paper's argument that j(m) = j[m] is bad, not an
assumption that the target already contains a counterexample. -/
theorem moved_badness (Z : M.Models ZF) (ZN : N.Models ZF)
    (el : Elementary M N j) (inc : TransitiveCopy N M back)
    (ord : M.IsOrdinal κ) (above : M.mem ω κ)
    {a₀ κ₀ B₀ R₀ f : N.Domain}
    (rank : V_d J₀ κ₀ R₀) (bk : back κ₀ = κ) (ba : back a₀ = a) (bb : back B₀ = B)
    (restrict : ∀ x y, N.PairMember J₀ x y f ↔ N.mem x B₀ ∧ j (back x) = y)
    (fixed : ∀ x, N.mem x R₀ → N.PairMember J₀ x x f)
    (bad : BadFamily I₀ k ω κ r B E a)
    {n : Nat} {φ : Formula 1 (n+1)} {p : Fin n → M.Domain}
    (fc : φ.FreeClosed) (source : DefinesGood I₀ k ω κ r B E φ p)
    (target : DefinesGood J₀ k (j ω) (j κ) s (j B) (j E) φ (fun i => j (p i))) :
    ∀ m, N.mem m a₀ → ∃ J, (∀ y, N.mem y J ↔
      ∃ x, N.mem x m ∧ N.PairMember J₀ x y f) ∧ ¬Good J₀ k (j ω) (j κ) s (j B) (j E) J := by
  intro m ma
  have ma' := (inc.mem _ _).mpr ma
  rw [ba] at ma'
  obtain ⟨elem, small, no⟩ := (bad _).mp ma'
  have ini := inc.initial rank bk restrict fixed ZN
  refine ⟨j (back m), ?_, fun h => no ((good_image el fc source target (back m)).mp h)⟩
  intro y
  rw [el.small_image K L Z ord above ini small]
  constructor
  · rintro ⟨z, zm, zy⟩
    obtain ⟨x, xm, rfl⟩ := inc.at_mem zm
    have xb := elem.1 _ zm
    rw [← bb] at xb
    exact ⟨x, xm, (restrict x y).mpr ⟨(inc.mem _ _).mp xb, zy⟩⟩
  · rintro ⟨x, xm, e⟩
    exact ⟨back x, (inc.mem _ _).mpr xm, ((restrict _ _).mp e).2⟩

end Transfer
end UltimateL.CaptureModel
