import UltimateL_WoodinGHDelayTail

/-! The chart-level Martin–Monk contradiction, entirely in the actual
ground coding. The remaining analytic data are explicit: native solved
response charts with strict delay, and a head predicate with UB. -/
namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem iff_cancel_neg {p q : Prop} (h : (¬ p) ↔ (¬ q)) : p ↔ q :=
  Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

private theorem change_one_sign {p q a : Prop} (h : p ↔ ¬ q) :
    ¬ ((p ↔ a) ↔ (q ↔ a)) := by
  intro agree
  apply iff_not_self
  have eq : p ↔ q := by
    by_cases ha : a
    · simpa [ha] using agree
    · apply iff_cancel_neg
      simpa [ha] using agree
  exact eq.symm.trans h

private theorem match_one_sign {p q a b : Prop} (h : p ↔ q)
    (agree : (p ↔ a) ↔ (q ↔ b)) : a ↔ b := by
  by_cases hp : p
  · have hq := h.mp hp
    simpa [hp,hq] using agree
  · have hq : ¬ q := fun yes => hp (h.mpr yes)
    apply iff_cancel_neg
    simpa [hp,hq] using agree

/-- As soon as the simultaneous strictly delayed chart equations have
actual solutions for all characteristic inputs, their head color
cannot be UB. The chart family's totality is a separate premise;
no claim about AD or the existence of uniform response strategies. -/
theorem gh_delay_head_not_ub {w R P A Head d e z : M.Domain}
    (real : Baire_d I w R) (hd : M.mem d w) (he : M.mem e w) (de : d ≠ e)
    (family : M.IsSetFunctionFromTo I A w P)
    (zero : ∀ b, ¬ M.mem b z) (zw : M.mem z w)
    (good : M.Domain → M.Domain → Prop)
    (solve : ∀ r, M.mem r R → ∃ L, M.IsSetFunctionFromTo I L w R ∧ good r L)
    (head : ∀ r L a x, good r L → Rd_entry_d (M := M) z a A → Rd_entry_d (M := M) z x L →
      (M.mem r Head ↔ M.mem x a))
    (eqn : ∀ r L i j a b x y, good r L → M.SuccessorOf j i →
      Rd_entry_d (M := M) i a A → Rd_entry_d (M := M) j b A →
      Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) j y L →
      (M.mem x a ↔ (Rd_entry_d (M := M) i d r ↔ M.mem y b)))
    (delay : ∀ r s L H i j p q x y u v, good r L → good s H →
      (Rd_entry_d (M := M) i d r ↔ Rd_entry_d (M := M) i d s) →
      M.SuccessorOf j i → M.mem p w → M.SuccessorOf q p →
      Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) i y H →
      Rd_entry_d (M := M) j u L → Rd_entry_d (M := M) j v H →
      Initial (M := M) p u v → Initial (M := M) q x y) :
    ¬ UniversalBaire (M := M) w R Head := by
  apply gh_single_bit_color_not_ub CM real hd he
  intro n nw v t r s changed charR charS
  obtain ⟨L,lf,gl⟩ := solve r ((real.2 r).mpr (fn0_function_l K charR.1))
  obtain ⟨H,hf,gh⟩ := solve s ((real.2 s).mpr (fn0_function_l K charS.1))
  have same i (iw : M.mem i w) (ne : i ≠ n) :
      Rd_entry_d (M := M) i d r ↔ Rd_entry_d (M := M) i d s := by
    rw [charR.digit de iw,charS.digit de iw]
    simpa [ne, Classical.not_not] using (changed i iw).symm
  have flipped : Rd_entry_d (M := M) n d r ↔ ¬ Rd_entry_d (M := M) n d s := by
    rw [charR.digit de nw,charS.digit de nw]
    exact ((not_congr (changed n nw)).trans (by simp [Classical.not_not])).symm
  have tail := gh_delay_tail_unique Z real lf hf (n := n)
    (fun i j p q x y u v ni ij pw pq ix iy ju jv init =>
      delay r s L H i j p q x y u v gl gh
        (same i (lf.input_mem_of_pairMember ix) (fun e' => KP.mem_irrefl_d K n (e' ▸ ni)))
        ij pw pq ix iy ju jv init)
  have flips a x y (na : Rd_entry_d (M := M) n a A)
      (nx : Rd_entry_d (M := M) n x L) (ny : Rd_entry_d (M := M) n y H) :
      ¬ (M.mem x a ↔ M.mem y a) := by
    obtain ⟨j,nj,jw⟩ := real.1.1.2 n nw
    obtain ⟨b,_,jb⟩ := family.2.2 j jw
    obtain ⟨u,_,ju⟩ := lf.2.2 j jw
    obtain ⟨v,_,jv⟩ := hf.2.2 j jw
    obtain rfl := tail j u v nj.predecessor_mem ju jv
    intro eq
    exact change_one_sign flipped
      ((eqn r L n j a b x u gl nj na jb nx ju).symm.trans
        (eq.trans (eqn s H n j a b y u gh nj na jb ny jv)))
  obtain ⟨a,_,za⟩ := family.2.2 z zw
  obtain ⟨x,_,zx⟩ := lf.2.2 z zw
  obtain ⟨y,_,zy⟩ := hf.2.2 z zw
  have nope := gh_delay_head_agreement_impossible Z real family lf hf zero za zx zy flips
    (fun i j b c u v u' v' in' ij ib jc iu iv ju jv eq =>
      match_one_sign (same i (lf.input_mem_of_pairMember iu)
          (fun e' => KP.mem_irrefl_d K n (e' ▸ in')))
        ((eqn r L i j b c u u' gl ij ib jc iu ju).symm.trans
          (eq.trans (eqn s H i j b c v v' gh ij ib jc iv jv)))) nw
  have noBoth : ¬ (M.mem r Head ↔ M.mem s Head) := fun eq =>
    nope ((head r L a x gl za zx).symm.trans (eq.trans (head s H a y gh za zy)))
  exact ⟨fun first second => noBoth (iff_of_true first second),
    fun second => Classical.byContradiction (fun first => noBoth (iff_of_false first second))⟩

#print axioms gh_delay_head_not_ub
end UltimateL.Intro.Category
