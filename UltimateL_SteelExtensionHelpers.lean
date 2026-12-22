import UltimateL_SteelAssembly
import UltimateL_SteelCountable
import UltimateL_SteelGroundSound

/-!
# Structural helper lemmas for countable-tower Steel extensions

Collects zero-axiom bridges between:
* `Represents` / `Normalized` / `BadBranch` / `Descent` polarity conversions,
* `GroundTreeBaire` + `ExtensionRepresentation` → `WFSteel`, and
* global `LocalTrees` on countable-tower extensions → `WFSteel`.

All theorems are proved directly from the already-compiled base modules
without introducing any `sorry` or additional axioms.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Intro UltimateL.CoveringInternal
open UltimateL.Seed

universe u
variable {M : Structure.{u}}

section LabelsHelpers

/-- The code assigned by `Labels` to a finite sequence is unique. -/
theorem Labels.unique_code {w Q n m s : M.Domain}
    (labels : Labels (M := M) w Q)
    (hn : Rd_entry_d (M := M) n s Q)
    (hm : Rd_entry_d (M := M) m s Q) :
    n = m :=
  labels.2.2 n m s hn hm

/-- Every finite sequence from `k ∈ w` into `w` receives a label in `w`. -/
theorem Labels.has_code {w Q k s : M.Domain}
    (labels : Labels (M := M) w Q)
    (hk : M.mem k w) (hs : Fn0_d (M := M) k w s) :
    ∃ n, M.mem n w ∧ Rd_entry_d (M := M) n s Q :=
  (labels.2.1 s).mp ⟨k, hk, hs⟩

/-- Every label edge in `Q` encodes a finite sequence from some `k ∈ w` into `w`. -/
theorem Labels.is_finseq {w Q n s : M.Domain}
    (labels : Labels (M := M) w Q)
    (hn : M.mem n w) (edge : Rd_entry_d (M := M) n s Q) :
    ∃ k, M.mem k w ∧ Fn0_d (M := M) k w s :=
  (labels.2.1 s).mpr ⟨n, hn, edge⟩

end LabelsHelpers

section BranchPolarity

/-- Contrapositive polarity of a `Represents` test: non-membership in `A`
is equivalent to having a `BadBranch` witness. -/
theorem not_mem_iff_badBranch {w X Q p G A x : M.Domain}
    (test : M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x) :
    ¬ M.mem x A ↔ BadBranch (M := M) w X Q p G x :=
  (not_congr test).trans Classical.not_not

/-- If `x ∈ A` under a `Represents`-style test, then no `BadBranch` exists. -/
theorem not_badBranch_of_mem {w X Q p G A x : M.Domain}
    (test : M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x)
    (hx : M.mem x A) :
    ¬ BadBranch (M := M) w X Q p G x :=
  test.mp hx

/-- If `x ∉ A` under a `Represents`-style test, then a `BadBranch` exists. -/
theorem badBranch_of_not_mem {w X Q p G A x : M.Domain}
    (test : M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x)
    (hx : ¬ M.mem x A) :
    BadBranch (M := M) w X Q p G x :=
  (not_mem_iff_badBranch test).mp hx

/-- Direct extraction of `BadBranch` for any real `x ∈ R \ A` from `Represents`. -/
theorem Represents.exists_badBranch_of_not_mem {w R A T x : M.Domain}
    (rep : Represents (M := M) w R A T)
    (hx : M.mem x R) (notMem : ¬ M.mem x A) :
    ∃ X Q p S G, Labels (M := M) w Q ∧ Fn0_d (M := M) X X p ∧
      Fn0_d (M := M) w S G ∧ BadBranch (M := M) w X Q p G x := by
  obtain ⟨X, Q, p, S, G, labels, fp, fg, _, _, test⟩ := rep
  exact ⟨X, Q, p, S, G, labels, fp, fg, badBranch_of_not_mem (test x hx) notMem⟩

/-- Direct equivalence between `¬ M.mem x A` and an ordinal `Descent` for
any `RQNodeData` representation at `x ∈ R`. -/
theorem RQNodeData.not_mem_iff_descent {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R) :
    ¬ M.mem x A ↔
      Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) :=
  (not_congr (d.mem_iff_no_descent hx)).trans Classical.not_not

/-- If `x ∈ A` for an `RQNodeData` representation, there is no global ordinal `Descent`. -/
theorem RQNodeData.not_descent_of_mem {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R) (mem : M.mem x A) :
    ¬ Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) :=
  (d.mem_iff_no_descent hx).mp mem

end BranchPolarity

section NormalizedHelpers

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
variable {w P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (a : CountablePresentation CM order g)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

/-- For any `Normalized` representation in the countable-tower extension,
non-membership in `A` is equivalent to a `BadBranch` witness for the coded
support and projection. -/
theorem Normalized.exists_badBranch_of_not_mem {R T : M.Domain} {A x : D.Domain}
    (norm : Normalized CM order g a w R T A)
    (hx : D.mem x (i (j R))) (notMem : ¬ D.mem x A) :
    ∃ X p Q S G, Fn0_d (M := M) X X p ∧ Labels (M := N) (j w) Q ∧
      Fn0_d (M := D) (e w) S G ∧
      BadBranch (M := D) (e w) (e X) (i Q) (e p) G x := by
  obtain ⟨X, p, Q, S, G, fp, labels, fg, _, _, test⟩ := norm
  exact ⟨X, p, Q, S, G, fp, labels, fg, badBranch_of_not_mem (test x hx) notMem⟩

/-- If `x ∈ A` under a `Normalized` representation, then every matching
`(X, p, Q, S, G)` witness rules out `BadBranch` at `x`. -/
theorem Normalized.mem_iff_not_badBranch_at {R T : M.Domain} {A x : D.Domain}
    (norm : Normalized CM order g a w R T A)
    (hx : D.mem x (i (j R))) :
    ∃ X p Q S G, Fn0_d (M := M) X X p ∧ Labels (M := N) (j w) Q ∧
      Fn0_d (M := D) (e w) S G ∧
      (D.mem x A ↔ ¬ BadBranch (M := D) (e w) (e X) (i Q) (e p) G x) := by
  obtain ⟨X, p, Q, S, G, fp, labels, fg, _, _, test⟩ := norm
  exact ⟨X, p, Q, S, G, fp, labels, fg, test x hx⟩

end NormalizedHelpers

section GlobalReductions

/-- Combine `groundSound_iff_groundTreeBaire` with `steel_of_systems`:
`WFSteel` follows directly from `GroundTreeBaire` and `ExtensionRepresentation`. -/
theorem wfSteel_of_groundTreeBaire_and_extension
    (gtb : GroundTreeBaire.{u})
    (ext : ExtensionRepresentation.{u}) :
    WFSteel.{u} :=
  steel_of_systems (groundSound_iff_groundTreeBaire.mpr gtb) ext

/-- Countable-tower Steel inclusion follows from `LocalTrees` on every
universally Baire subset of `a.i.map (a.j R)` in the extension. -/
theorem countable_steel_of_localTrees
    (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic)
    (R Γ : c.M.Domain)
    (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ)
    (localTrees :
      ∀ A,
        (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
          A (a.i.map (a.j R)) →
        UniversalBaire
          (M := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J)
          (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        LocalTrees
          (ZFC.models_zf_l
            (ft_models_zfc_l c.C c.omega s.rank
              (Ct_carrier_d.refines_l (pairs c.C) s.carrier)
              s.order s.generic))
          a.i (a.j c.w) A) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ :=
  (countable_steel_iff_trees c.C s.order s.generic c.omega s.rank s.carrier a real good).mpr
    localTrees

/-- The global `LocalTrees` obligation for all well-founded countable-tower
extensions implies `WFSteel` (pairing with `full_reverse_wf` for the full tower). -/
def CountableTowerLocalTrees : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ (s : Window c)
      (a : CountablePresentation c.C s.order s.generic)
      (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      ∀ A,
        (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
          A (a.i.map (a.j R)) →
        UniversalBaire
          (M := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J)
          (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        LocalTrees
          (ZFC.models_zf_l
            (ft_models_zfc_l c.C c.omega s.rank
              (Ct_carrier_d.refines_l (pairs c.C) s.carrier)
              s.order s.generic))
          a.i (a.j c.w) A

/-- `WFSteel` follows immediately from `CountableTowerLocalTrees`. -/
theorem wfSteel_of_localTrees (h : CountableTowerLocalTrees.{u}) : WFSteel.{u} := by
  refine ⟨?_, full_reverse_wf⟩
  intro c wf s a R Γ real good
  exact countable_steel_of_localTrees c s a R Γ real good (h c wf s a R real)

/-- `CountableTowerTreeSelection` implies `CountableTowerLocalTrees` via
`localTrees_of_range` and `tower_ordinals`. -/
theorem countable_localTrees_of_selection
    (sel : CountableTowerTreeSelection.{u}) :
    CountableTowerLocalTrees.{u} := by
  intro c wf s a R real A sub ub
  let Z := ZFC.models_zf_l c.C
  let O := ct_order_l Z s.carrier s.order
  let CD := preserves_zfc_l O c.C s.generic
  let CN := ft_models_zfc_l c.C c.omega s.rank
    (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
  obtain ⟨p, hp⟩ := s.generic.inhabited
  let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
    ⟨c.omega, (inaccessible c.C c.sc).2.2, s.rank, s.carrier, s.order,
      O, ⟨p, (s.generic.proper p hp).1⟩⟩
  have el : Elementary a.j :=
    countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  let ρ : Env c.M 1 := ⟨fun _ => c.w, fun _ => c.w⟩
  have omN : (ft_structure_l Z s.order s.generic).IsOmega (a.j c.w) :=
    (Formula.satisfies_isOmega_iff (image_env_l a.j ρ) .newest).mp
      ((el _ (by simp -implicitDefEqProofs) ρ).mp
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr c.omega))
  obtain ⟨enum, onto⟩ := c.count
  have ext := extension_countable_l (B := s.P) (R := s.U) (z := s.P) (G := s.J) Z enum onto
  have we := RankTransfer.extension_wf Z O s.generic wf
  exact localTrees_of_range CN CD a.i
    (Subrelation.wf (fun {_ _} h => a.i.mem.mpr h) (InvImage.wf a.i.map we))
    ext (tower_ordinals c.C wf t s.generic a.i) omN (sel c wf s a R real A sub ub)

end GlobalReductions

end UltimateL.Sealing.Measure
