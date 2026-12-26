import UltimateL_SteelPullback

/-! Pull back an ordinal counted only in the extension. The two objects
to recover are a subset of ω and a relation on ω, not a chosen collapse
of that relation. No external well-foundedness is used. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

section
variable {N : Structure.{u}} {D : Structure.{v}}
  (ZN : N.Models ZF) (ZD : D.Models ZF) (i : FullMap N D)
local_alias "I" => kp_pair_l (ZF.modelsKP ZN)
local_alias "J" => kp_pair_l (ZF.modelsKP ZD)

theorem pull_ordinal_injection {X XX : N.Domain} {H : D.Domain}
    (prod : N.IsCartesianProduct I XX X X)
    (sets : ∀ t, D.MemberSubset t (i.map X) → ∃ b, i.map b = t)
    (rels : ∀ t, D.MemberSubset t (i.map XX) → ∃ b, i.map b = t)
    (ord : D.IsOrdinal H) (small : D.CardinalLessOrEqual J H (i.map X)) :
    ∃ h, i.map h = H ∧ N.IsOrdinal h ∧ N.CardinalLessOrEqual I h X := by
  obtain ⟨f, inj⟩ := small
  obtain ⟨T, R, sub, rel, wo, typ⟩ :=
    ZF.exists_wellOrderRealization_of_ordinalInjection ZD J ord inj
  obtain ⟨t, rfl⟩ := sets T sub
  have sub' := (image_subset_iff_l i.map i.inj i.full).mp sub
  have square := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    i.map i.inj i.full prod
  have bound : D.MemberSubset R (i.map XX) := by
    intro p hp
    obtain ⟨x, y, xy⟩ := rel.1 p hp
    have h := rel.2 x y ⟨p, xy, hp⟩
    exact (square p).mpr ⟨x, sub x h.1, y, sub y h.2, xy⟩
  obtain ⟨r, rfl⟩ := rels R bound
  have rr : N.IsSetRelation I r := by
    intro p hp
    obtain ⟨x, _, y, _, pair⟩ := (prod p).mp (i.mem.mp (bound _ (i.mem.mpr hp)))
    exact ⟨x, y, pair⟩
  have well := wellorder_reflect_l (ZF.modelsKP ZN) (ZF.modelsKP ZD) i.map i.inj i.full rr wo
  obtain ⟨h, ht, _⟩ := ZF.wellOrderType_existsUnique ZN I well
  have hi := wellorder_type_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZD) i.map i.inj i.full ht
  obtain ⟨_, _, uniq⟩ := ZF.wellOrderType_existsUnique ZD J wo
  obtain ⟨g, ⟨⟨fg, one⟩, _⟩⟩ := Structure.Equinumerous.symm ZN I
    (Structure.IsWellOrderType.equinumerous ZN I well ht)
  refine ⟨h, (uniq _ hi).trans (uniq _ typ).symm, ?_, g, ⟨fg.1, fg.2.1, ?_⟩, one⟩
  · exact (KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZD) i.map i.inj i.full).mpr
      (by rwa [(uniq _ hi).trans (uniq _ typ).symm])
  · intro x hx
    obtain ⟨y, hy, xy⟩ := fg.2.2 x hx
    exact ⟨y, sub' _ hy, xy⟩
end

variable (c : Context.{u}) (s : Window c)
  (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "N" => ft_structure_l Z s.order s.generic
local_alias "D" => extension_l c.M Z s.P s.U s.P s.J
local_alias "CN" => ft_models_zfc_l c.C c.omega s.rank
  (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "ZD" => preserves_zf_l (ct_order_l Z s.carrier s.order) Z s.generic
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)

theorem countable_ordinal_preimage {H : D.Domain}
    (ord : D.IsOrdinal H) (small : D.CardinalLessOrEqual ID H (a.i.map (a.j c.w))) :
    ∃ h, a.i.map h = H ∧ N.IsOrdinal h ∧ N.CardinalLessOrEqual IN h (a.j c.w) := by
  obtain ⟨w2, prod⟩ := ZF.exists_cartesianProduct ZN IN (a.j c.w) (a.j c.w)
  have zN : N.Models ZF := ZN
  obtainₛ idω, hid := ⟪idₛ(a.j c.w)⟫ using IN
  have self : N.CardinalLessOrEqual IN (a.j c.w) (a.j c.w) := ⟨idω, hid.1⟩
  obtain ⟨R, real⟩ := baire_exists_l (pairs c.C) Z c.omega
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  let ρ : Env c.M 2 := ⟨fun i => [c.w,R].get i, fun _ => c.w⟩
  have om : N.IsOmega (a.j c.w) :=
    ((baire_sat_l IN ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1)).mp
      ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp
        ((baire_sat_l (pairs c.C) Z.1 ρ (.bound 0) (.bound 1)).mpr real))).1
  have small2 := ZF.countable_product_l IN ZN om self self prod
  exact pull_ordinal_injection ZN ZD a.i prod
    (fun _ => countable_pullback_subset c s a self)
    (fun _ => countable_pullback_subset c s a small2) ord small

#print axioms pull_ordinal_injection
#print axioms countable_ordinal_preimage
end UltimateL.Sealing
