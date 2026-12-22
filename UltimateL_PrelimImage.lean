import YesMetaZFC.SetTheory.Stationary.FullHeightBound

/-! # Bounded representatives in the stationary tower
A fixed-parameter two-way interface to the upstream image theorem for
use in §2.1 and the restriction of the factor map in §2.2. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u

theorem mem_image_iff {M : Structure.{u}} (zf : M.Models ZF)
    {P R : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P R P G) {q p : Ft_raw_m zf order g} {X : M.Domain}
    (h : Ft_image_d zf order g X p) :
    ft_member_d zf order g q p ↔ ∃ r : Ft_rep_m (kp_pair_l (ZF.modelsKP zf)) G,
      ft_class_l zf order g r = q ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zf)) r.graph r.condition X := by
  constructor
  · exact ft_image_representative_l zf order g h
  · rintro ⟨r, rfl, fn⟩
    obtain ⟨c, const, rfl⟩ := h
    obtain ⟨a, ha, ar, ac⟩ := ft_generic_common_l order g r.generic c.generic
    refine (ft_class_member_l zf order g r c).mpr ⟨a, ha, ar, ac, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := r.eval_total_l _ zf.1 ar hz
    exact ⟨x, X, hx, const.eval_l zf ac hz, hx.elim fun _ h => fn.output_mem_of_pairMember h.2⟩

end UltimateL.Prelim
