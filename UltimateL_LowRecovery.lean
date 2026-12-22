import UltimateL_LowReadout

/-!
# Remark 2.16: G is recoverable without the parent collapse

Given a transitive inclusion of a model containing the projected union
and the old tower, G is exhibited as an actual set in that model. Its
image contains exactly the elements of the induced filter, not merely
a family meeting a collection of dense sets.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace

universe u v
variable {M N : Structure.{u}} {T : Structure.{v}} {a : Parameters M}
    {K H : M.Domain → Prop} {e : M.Domain → N.Domain}
    {U Y B π σ d L W f g : N.Domain}
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (nb : Nonempty {x // N.mem x B}) (na : Nonempty {x // M.mem x a.thetaRank})
local notation "D" => rt_model_l B nb
local notation "V" => rt_model_l a.thetaRank na

include h in
theorem CollapsedSide.recover_induced (z : M.Models ZF) (n : N.Models ZF)
    (data : a.RankData (kp_pair_l (ZF.modelsKP z)))
    {j : (D).Domain → (V).Domain} (pe : Pe_d (M := D) (N := V) j)
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val)
    (hl : Trace N U (e a.low) L)
    (c : Collapse N L W f g) (cut : ∀ x y, Rd_entry_d x y f ↔ N.mem x L ∧ Rd_entry_d x y π)
    {P : (D).Domain} (jp : (j P).val = a.tower)
    (t : T.Models ZF) (i : T.Domain → N.Domain)
    (inj : Function.Injective i)
    (full : ∀ x y, N.mem y (i x) ↔ ∃ b, T.mem b x ∧ i b = y)
    {l q : T.Domain} (li : i l = L) (qi : i q = e a.tower) :
    ∃ G₀, ∀ x, N.mem x (i G₀) ↔ ∃ b, Induced D V j P b ∧ b.val = x := by
  subst L
  obtain ⟨G₀, code⟩ := recover_code i inj full t n q c
  have πp := (h.collapse.converse _ _).mp (graph P)
  rw [jp] at πp
  have πb b := (h.collapse.converse _ _).mp (graph b)
  refine ⟨G₀, fun x => ?_⟩
  rw [code x, qi]
  constructor
  · rintro ⟨y, _, yp, yx, cy⟩
    have yπ := ((cut y x).mp yx).2
    let b : (D).Domain := ⟨x, (h.collapse.iso.function.bound_l yπ).2⟩
    have bp : N.mem b.val P.val := (h.collapse.iso.member _ _ _ _ yπ πp).mp yp
    have eq := h.collapse.iso.injective _ _ _ yπ (πb b)
    exact ⟨b, (h.caught_low nb na z data pe range hl jp bp).mp (eq ▸ cy), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    have yp := (h.collapse.iso.member _ _ _ _ (πb b) πp).mpr hb.1
    have yl := ((hl _).mpr ⟨(h.realized _).mpr ⟨_, (range _).mp ⟨b, rfl⟩, rfl⟩,
      (image_member_l e h.inj h.full).mpr
        (v_transitive_l _ data.lowRank _ (data.lowInside a.tower (by simp [Parameters.lowNames]))
          _ ((image_member_l e h.inj h.full).mp yp))⟩)
    exact ⟨_, yl, yp, (cut _ _).mpr ⟨yl, πb b⟩,
      (h.caught_low nb na z data pe range hl jp hb.1).mpr hb⟩

variable (C : M.Models ZFC) {P R : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

include h in
theorem CollapsedSide.projected_low_ground (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    {j : (D).Domain → (V).Domain}
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (pw : Rd_entry_d (e a.low) W π) (x : M.Domain) :
    unionK M H x ↔ ∃ b, N.mem b.val W ∧ (j b).val = x := by
  constructor
  · intro hx
    have xl := ((proj.union C data side gen _).mp hx).2
    have xt := v_transitive_l _ data.middleRank _
      (ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove) _ xl
    obtain ⟨b, bw, eq⟩ := (h.projected_low C data side gen proj nb na graph pw ⟨x, xt⟩).mpr hx
    exact ⟨b, bw, congrArg Subtype.val eq⟩
  · rintro ⟨b, bw, rfl⟩
    exact (h.projected_low C data side gen proj nb na graph pw _).mp ⟨b, bw, rfl⟩

end UltimateL.CoveringInternal
