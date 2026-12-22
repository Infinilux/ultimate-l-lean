import UltimateL_FullCoding
import UltimateL_CollapseTrace
import YesMetaZFC.SetTheory.Stationary.FullPowerGeneric
import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeedSyntax
import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.Stationary.FullTowerSeed
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-!
# The factor of the actual YesMetaZFC tower ultrapower (Claim 2.17.2)

The identity of the seed is the defining condition for `Induced`.
We transport ordinary first-order formulas on finitely many ground-model
representatives; no external graph is used as a representative.
-/

namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace
open YesMetaZFC.SetTheory.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}

set_predicate Graph_d / graph_m (A F) in M :=
  ⟪(∀ z ∈ A, ∃ x, rd_entry0_sat_l(z,x,F)) ∧
    ∀ z x y, rd_entry0_sat_l(z,x,F) → rd_entry0_sat_l(z,y,F) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

variable {P : M.Domain}

theorem graph_map (e : Pe_d (M := M) (N := N) j)
    (m : M.Models KP) (n : N.Models KP) (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) :
    Graph_d (M := N) (j r.condition) (j r.graph) := by
  let ρ : Env M 2 := ⟨Fin.cases r.condition (fun _ => r.graph), fun _ => P⟩
  have h : Graph_d (M := M) r.condition r.graph :=
    ⟨fun z h => (r.domain z).mp h, r.function.2⟩
  exact (graph_sat_l n.1 (image_env_l j ρ) .newest (.bound 1)).mp
    ((e _ (by simp -implicitDefEqProofs) ρ).mp
      ((graph_sat_l m.1 ρ .newest (.bound 1)).mpr h))

def AtSeed (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain)
    (A : M.Domain) (t : N.Domain) : Prop := ∀ x, N.mem x t ↔ image M N j A x

theorem AtSeed.unique (en : Extensional N) {A : M.Domain} {t t' : N.Domain}
    (h : AtSeed M N j A t) (h' : AtSeed M N j A t') : t = t' :=
  en.eq_of_same_members t t' (fun x => (h x).trans (h' x).symm)

theorem AtSeed.restrict (e : Pe_d (M := M) (N := N) j)
    {A B : M.Domain} {z t : N.Domain} (h : AtSeed M N j A z)
    (sub : M.MemberSubset B A) (cap : Sp_inter_d (M := N) (j B) z t) :
    AtSeed M N j B t := by
  intro x
  rw [cap x, h x]
  constructor
  · rintro ⟨⟨y, _, rfl⟩, hy⟩
    exact ⟨y, (mem_iff e y B).mpr hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, sub y hy, rfl⟩, (mem_iff e y B).mp hy⟩

variable (e : Pe_d (M := M) (N := N) j) (m : M.Models KP) (n : N.Models KP)

def Represents (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) (x : N.Domain) : Prop :=
  ∃ t, AtSeed M N j r.support t ∧ Rd_entry_d (M := N) t x (j r.graph)

include e n in
theorem exists_value (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) :
    ∃ x, Represents m r x := by
  obtain ⟨_, A, hA, t, ht, seed⟩ := r.generic
  obtain ⟨x, hx⟩ := (graph_map e m n r).1 t ht
  exact ⟨x, t, (hA.eq m.1 r.union) ▸ seed, hx⟩

noncomputable def value (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) :=
  Classical.choose (exists_value e m n r)

theorem value_spec (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) :
    Represents m r (value e m n r) := Classical.choose_spec (exists_value e m n r)

theorem value_eq {r : Ft_rep_m (kp_pair_l m) (Induced M N j P)}
    {x : N.Domain} (h : Represents m r x) : value e m n r = x := by
  obtain ⟨t, seed, ht⟩ := value_spec e m n r
  obtain ⟨t', seed', ht'⟩ := h
  exact (graph_map e m n r).2 t' _ _ ((seed.unique n.1 seed') ▸ ht) ht'


section Comparison
variable (Z : M.Models ZF)

/-- First-order transfer at a common generic condition. This argument
only uses the defining property of the induced filter. -/
theorem transfer {d : Nat} (φ : Formula 0 d) (hφ : φ.FreeClosed)
    (r : Fin d → Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) (Induced M N j P))
    (o : M.Domain) (h : Ft_holds_d Z φ r o) :
    Definitional.Semantics.satisfies Semantics.interpretation
      (⟨fun i => value e (ZF.modelsKP Z) n (r i), fun _ => j o⟩ : Env N d) φ := by
  obtain ⟨a, ⟨_, B, hB, t, ht, hs⟩, cover, truth⟩ := h
  let ρ : Env M (d+d+1) := (ft_parameter_env_l (ZF.modelsKP Z) r o).push a
  let X : Fin d → Term (d+d+1+1) := fun i => Term.bound (Fin.castAdd d i).succ.succ
  let F : Fin d → Term (d+d+1+1) := fun i => Term.bound (Fin.natAdd d i).succ.succ
  let point := ft_point_m φ X F .newest
  have closed : (Formula.forallMem .newest point).FreeClosed :=
    (Formula.forallMem_freeClosed _ _).mpr
      ⟨rfl, ft_point_closed_l φ hφ X F _ (fun _ => rfl) (fun _ => rfl) rfl⟩
  have xs z i : (X i).eval (ρ.push z) = (r i).support := by
    change (Fin.addCases (fun k => (r k).support) (fun k => (r k).graph)
      (Fin.castAdd d i) : M.Domain) = _
    exact Fin.addCases_left i
  have fs z i : (F i).eval (ρ.push z) = (r i).graph := by
    change (Fin.addCases (fun k => (r k).support) (fun k => (r k).graph)
      (Fin.natAdd d i) : M.Domain) = _
    exact Fin.addCases_right i
  have source : Formula.satisfies ρ (Formula.forallMem .newest point) := by
    apply (Formula.satisfies_forallMem_iff ρ .newest point).mpr
    intro z hz
    obtain ⟨w, hw, ok⟩ := truth z hz
    apply (ft_point_sat_l (ZF.modelsKP Z) (ρ.push z) φ X F .newest).mpr
    refine ⟨w, fun i => ?_, ok⟩
    rw [xs, fs]
    exact hw i
  have target := (Formula.satisfies_forallMem_iff (image_env_l j ρ) .newest point).mp
    ((e _ closed ρ).mp source) t ht
  obtain ⟨w, hw, ok⟩ := (ft_point_sat_l n ((image_env_l j ρ).push t) φ X F .newest).mp target
  have eq : w = fun i => value e (ZF.modelsKP Z) n (r i) := by
    funext i
    apply Eq.symm
    apply value_eq e (ZF.modelsKP Z) n
    have xs' : (X i).eval ((image_env_l j ρ).push t) = j (r i).support := congrArg j (xs a i)
    have fs' : (F i).eval ((image_env_l j ρ).push t) = j (r i).graph := congrArg j (fs a i)
    obtain ⟨s, cap, edge⟩ := hw i
    rw [xs'] at cap
    rw [fs'] at edge
    have seed : AtSeed M N j B t := hs
    have sub := (ft_le_read_l Z.1 hB (r i).union (cover i)).1
    exact ⟨s, seed.restrict e sub cap, edge⟩
  exact (pure_closed_env_l φ hφ (ρ := ⟨w, ((image_env_l j ρ).push t).free⟩) eq).mp ok

theorem value_congr {r s : Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) (Induced M N j P)}
    (h : Ft_eq_d (kp_pair_l (ZF.modelsKP Z)) r s) :
    value e (ZF.modelsKP Z) n r = value e (ZF.modelsKP Z) n s := by
  let p : Fin 2 → Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) (Induced M N j P) :=
    Fin.cases r (Fin.cases s Fin.elim0)
  let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
  have point : Ft_holds_d Z φ p P := by
    obtain ⟨a, ha, hr, hs, agree⟩ := h
    refine ⟨a, ha, Fin.cases hr (Fin.cases hs (fun i => Fin.elim0 i)), fun z hz => ?_⟩
    obtain ⟨x, y, hx, hy, eq⟩ := agree z hz
    let w : Fin 2 → M.Domain := Fin.cases x (Fin.cases y Fin.elim0)
    refine ⟨w, Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)), ?_⟩
    exact (st_eq_sat_l Z.1 (⟨w, fun _ => P⟩ : Env M 2) (.bound 0) (.bound 1)).mpr eq
  exact (st_eq_sat_l n.1 (⟨fun i => value e (ZF.modelsKP Z) n (p i),
    fun _ => j P⟩ : Env N 2) (.bound 0) (.bound 1)).mp
      (transfer e n Z φ (st_eq_closed_l _ _ rfl rfl) p P point)

end Comparison

section QuotientMap
variable (Z : M.Models ZF) {R : M.Domain}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (g : Generic_d M P R P (Induced M N j P))

/-- Explicit evaluation on σ“support descends to the actual quotient. -/
noncomputable def factor : (ft_structure_l Z order g).Domain → N.Domain :=
  Quotient.lift (value e (ZF.modelsKP Z) n) (fun _ _ eq => value_congr e n Z eq)

theorem factor_class (r : Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) (Induced M N j P)) :
    factor e n Z order g (ft_class_l Z order g r) = value e (ZF.modelsKP Z) n r := rfl

set_predicate Constant_d / constant_m (A F x) in M :=
  ⟪∀ z ∈ A, rd_entry0_sat_l(z,x,F)⟫

set_predicate Identity_d / identity_m (A F) in M :=
  ⟪∀ z ∈ A, rd_entry0_sat_l(z,z,F)⟫

theorem factor_image {x : M.Domain} {q : (ft_structure_l Z order g).Domain}
    (image : Ft_image_d Z order g x q) : factor e n Z order g q = j x := by
  obtain ⟨r, hr, rfl⟩ := image
  have const : Constant_d (M := M) r.condition r.graph x := hr
  let ρ : Env M 3 := ⟨Fin.cases r.condition (Fin.cases r.graph (fun _ => x)), fun _ => P⟩
  have read : Constant_d (M := N) (j r.condition) (j r.graph) (j x) :=
    (constant_sat_l n.1 (image_env_l j ρ) .newest (.bound 1) (.bound 2)).mp
      ((e _ (by simp -implicitDefEqProofs) ρ).mp
        ((constant_sat_l Z.1 ρ .newest (.bound 1) (.bound 2)).mpr const))
  obtain ⟨_, A, hA, t, ht, seed⟩ := r.generic
  rw [factor_class]
  exact value_eq e (ZF.modelsKP Z) n ⟨t, (hA.eq Z.1 r.union) ▸ seed, read t ht⟩

/-- In particular σ(a) is represented by a constant. -/
theorem constant (x : M.Domain) : ∃ q, factor e n Z order g q = j x := by
  obtain ⟨q, hq⟩ := ft_image_total_l Z order g x
  exact ⟨q, factor_image e n Z order g hq⟩

/-- An actual ground identity graph produces the entire seed, not just
each of its points, as a quotient image. -/
theorem seed {a A : M.Domain} (ha : Induced M N j P a) (union : M.IsUnionOf A a) :
    ∃ q, AtSeed M N j A (factor e n Z order g q) := by
  obtain ⟨r, ra, _, rep⟩ := ft_seed_rep_l (kp_pair_l (ZF.modelsKP Z)) Z ha union
    (show M.MemberSubset A A from fun _ h => h)
  have ident : Identity_d (M := M) a r.graph := by
    intro z hz
    apply (rep.2 z (ra.symm ▸ hz) z).mpr
    exact fun x => ⟨fun hx => ⟨hx, (union x).mpr ⟨z, hz, hx⟩⟩, And.left⟩
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => r.graph), fun _ => P⟩
  have read : Identity_d (M := N) (j a) (j r.graph) :=
    (identity_sat_l n.1 (image_env_l j ρ) .newest (.bound 1)).mp
      ((e _ (by simp -implicitDefEqProofs) ρ).mp
        ((identity_sat_l Z.1 ρ .newest (.bound 1)).mpr ident))
  obtain ⟨_, B, hB, t, ht, hs⟩ := ha
  have seed : AtSeed M N j A t := (hB.eq Z.1 union) ▸ hs
  have supEq : A = r.support := (show M.IsUnionOf A r.condition from ra.symm ▸ union).eq Z.1 r.union
  refine ⟨ft_class_l Z order g r, ?_⟩
  have hx : Represents (ZF.modelsKP Z) r t := ⟨t, supEq ▸ seed, read t ht⟩
  rw [factor_class, value_eq e (ZF.modelsKP Z) n hx]
  exact seed

end QuotientMap

section Elementarity
variable (C : M.Models ZFC) {ω δ V R : M.Domain}
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V)
  (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (g : Generic_d M P R P (Induced M N j P))
include hω rank carrier

/-- Łoś + the induced trace, for every project formula and all parameter tuples.
The tower may be any refinement supported by the library's Łoś theorem. -/
theorem elementary :
    Pe_d (M := ft_structure_l (ZFC.models_zf_l C) order g) (N := N)
      (factor e n (ZFC.models_zf_l C) order g) := by
  let Z := ZFC.models_zf_l C
  let U := ft_structure_l Z order g
  let k := factor e n Z order g
  intro d φ hφ ρ
  obtain ⟨r, hr⟩ := wt_collect_l
    (α := Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) (Induced M N j P))
    (P := fun i r => ft_class_l Z order g r = ρ.bound i)
    (fun i => Quotient.exists_rep (ρ.bound i))
  have pos (ψ : Formula 1 d) (closed : ψ.FreeClosed) (sat : Formula.satisfies ρ ψ) :
      Formula.satisfies (image_env_l (M := U) (N := N) k ρ) ψ := by
    let p := source_core_l ψ
    have free := source_core_closed_l ψ closed
    have inU := (source_core_sat_l ψ ρ).mpr sat
    have evidence := (ft_los_l C hω rank carrier order g p free r ρ
      (fun i => (hr i).symm) P).mp inU
    have target := transfer e n Z p free r P evidence
    apply (source_core_sat_l ψ _).mp
    have same : (fun i => value e (ZF.modelsKP Z) n (r i)) =
        (image_env_l (M := U) (N := N) k ρ).bound :=
      funext fun i => congrArg k (hr i)
    exact (pure_closed_env_l p free
      (ρ := ⟨fun i => value e (ZF.modelsKP Z) n (r i), fun _ => j P⟩) same).mp target
  exact ⟨pos φ hφ, fun h => Classical.byContradiction fun no => pos (.neg φ) hφ no h⟩

end Elementarity

end UltimateL.Seed
