import UltimateL_WoodinLocalWadge
import UltimateL_Intro_Tagged

/-! Reading a column of a real code by prefixing a digit. The graph is
constructed in ZF and the modulus is valid for internal natural numbers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A B E z a : M.Domain}

set_predicate PrefixDigit / prefixDigit_m (z a x y) in M :=
  ⟪∀ i, ∀ j, rd_entry0_sat_l(i,j,y) ↔
    ((i = z ∧ j = a) ∨ ∃ k, rd_entry0_sat_l(k,j,x) ∧ KP.succ0_sat_l(i,k))⟫

theorem prefix_digit_map (real : Baire_d I w R)
    (zero : ∀ i, ¬ M.mem i z) (ha : M.mem a w) :
    ∃ h, Map (M := M) w R h ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
      Rd_entry_d (M := M) x y h →
      Rd_entry_d (M := M) z a y ∧ Shift (M := M) w y x := by
  have ext (i j : M.Domain) : i = j ↔ ∀ t, M.mem t i ↔ M.mem t j :=
    ⟨by rintro rfl t; exact Iff.rfl, Z.1.eq_of_same_members i j⟩
  obtainₛ (point) h, fh, law := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ PrefixDigit(z,a,x,y)⟫ using I
  case total =>
    intro x hx
    obtain ⟨y, fy, cons⟩ := cons_omega_l I Z real.1 zero ha ((real.2 x).mp hx)
    exact ⟨y, (real.2 y).mpr fy, fun i j => (cons.2 i j).trans
      (or_congr (and_congr (ext i z) (ext j a)) Iff.rfl)⟩
  case unique =>
    rintro x _ y v ⟨hy, py⟩ ⟨hv, pv⟩
    apply ((real.2 y).mp hy).1.1.eq_of_pairMember_iff Z.1 ((real.2 v).mp hv).1.1
    exact fun i j => (py i j).trans (pv i j).symm
  refine ⟨h, ⟨fn0_of_function_l (ZF.modelsKP Z) fh, ?_⟩, ?_⟩
  · intro x _ y _ xy i hi
    have py := ((law x y).mp xy).2.2
    refine ⟨i, hi, ?_⟩
    intro u _ v _ uv near j ij
    apply (((law u v).mp uv).2.2 i j).mpr
    rcases (py i j).mp ij with head | ⟨k, kj, si⟩
    · exact Or.inl head
    · exact Or.inr ⟨k, near k si.predecessor_mem j kj, si⟩
  · intro x _ y hy xy
    have p : Cons_d I z a x y := ⟨((real.2 y).mp hy).1.1,
      fun i j => (((law x y).mp xy).2.2 i j).trans
        (or_congr (and_congr (ext i z).symm (ext j a).symm) Iff.rfl)⟩
    exact ⟨(p.2 z a).mpr (.inl ⟨rfl, rfl⟩), fun _ hi _ _ sj _ _ =>
      (Cons_d.successor_l I Z real.1 zero hi sj p).symm⟩

/-- Both components reduce positively to the same tagged code. -/
theorem tagged_reductions (real : Baire_d I w R) (zero : ∀ i, ¬ M.mem i z)
    (hz : M.mem z w) (ha : M.mem a w) (ne : z ≠ a)
    (tag : Tagged (M := M) w z a R A B E) :
    Reduces (M := M) w R A E ∧ Reduces (M := M) w R B E := by
  obtain ⟨f, mf, lf⟩ := prefix_digit_map Z real zero hz
  obtain ⟨g, mg, lg⟩ := prefix_digit_map Z real zero ha
  refine ⟨⟨f, mf, ?_⟩, ⟨g, mg, ?_⟩⟩
  · intro x hx y hy xy
    obtain ⟨head, sh⟩ := lf x hx y hy xy
    have no : ¬ Rd_entry_d (M := M) z a y :=
      fun e => ne (((real.2 y).mp hy).1.2 z z a head e)
    rw [tag.read Z real hy hx sh]
    simp [head, no]
  · intro x hx y hy xy
    obtain ⟨head, sh⟩ := lg x hx y hy xy
    have no : ¬ Rd_entry_d (M := M) z z y :=
      fun e => ne (((real.2 y).mp hy).1.2 z z a e head)
    rw [tag.read Z real hy hx sh]
    simp [head, no]

theorem localUBAt_components (real : Baire_d I w R) (zero : ∀ i, ¬ M.mem i z)
    (hz : M.mem z w) (ha : M.mem a w) (ne : z ≠ a)
    (tag : Tagged (M := M) w z a R A B E) (ub : LocalUBAt Z d w R E) :
    LocalUBAt Z d w R A ∧ LocalUBAt Z d w R B := by
  obtain ⟨left, right⟩ := tagged_reductions Z real zero hz ha ne tag
  exact ⟨localUBAt_of_reduces Z d real left ub, localUBAt_of_reduces Z d real right ub⟩

#print axioms prefix_digit_map
#print axioms tagged_reductions
#print axioms localUBAt_components
end UltimateL.Intro.RankMarker
