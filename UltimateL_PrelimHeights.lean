import UltimateL_PrelimDefinable
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # Recovering heights of named rank segments. -/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
    {r : M.Domain → M.Domain → Prop} {A X θ B β : M.Domain}
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- If an entire rank is a parameter of X, its height is in X as well.
The defining operation intersects the given parameter with the ordinals;
no satisfaction or replacement in the upper segment is presumed. -/
theorem Elem.height (el : Elem M r A X) (upper : V_d I θ A) (lower : V_d I β B)
    (named : M.mem B X) : M.mem β X := by
  have tr := v_transitive_l I upper
  have ba := el.1 _ named
  have ht := v_subset_mem_l I upper ba (ZF.v_ordinal_subset_l I Z lower)
  let ne : Nonempty {x // M.mem x A} := ⟨⟨B,ba⟩⟩
  let m := rt_model_l A ne
  let b : m.Domain := ⟨B,ba⟩
  let h : m.Domain := ⟨β,ht⟩
  let ρ : Env m 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : Formula 1 2 := .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 2)) (Formula.isOrdinal .newest)))
  have read (x : m.Domain) :
      Formula.satisfies (ρ.push x) φ ↔
        ∀ y : m.Domain, M.mem y.val x.val ↔ M.mem y.val B ∧ M.IsOrdinal y.val := by
    simp only [φ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff]
    apply forall_congr'
    intro y
    exact iff_congr Iff.rfl (and_congr Iff.rfl (rt_ordinal_iff_l tr ne K y))
  have good (y : M.Domain) : M.mem y β ↔ M.mem y B ∧ M.IsOrdinal y :=
    ⟨fun hy => ⟨ZF.v_ordinal_mem_l I Z lower hy,(v_ordinal_l I lower).mem hy⟩,
      fun hy => ZF.v_ordinal_height_l Z lower hy.2 hy.1⟩
  obtain ⟨x,hx,truth⟩ := el.witness (rt_presents ne) φ
    (by exact ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,by simp -implicitDefEqProofs⟩⟩) ρ (fun _ => named)
    ⟨h,(read h).mpr (fun y => good y.val)⟩
  have eq : x.val = β := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      exact (good y).mpr (((read x).mp truth ⟨y,tr _ x.property _ hy⟩).mp hy)
    · intro hy
      exact ((read x).mp truth ⟨y,tr _ ht _ hy⟩).mpr ((good y).mp hy)
  exact eq ▸ hx

theorem Parameters.HighCond.named_height {a : Parameters M}
    (h : a.HighCond I X) (d : a.RankData I) :
    M.mem a.lowHeight X :=
  h.1.height Z d.highRank d.lowRank (h.named_low d)

end UltimateL.Prelim
