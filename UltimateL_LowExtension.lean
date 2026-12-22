import UltimateL_ProjectedValue
import UltimateL_GenericRealization

/-!
# Remark 2.16, on actual forcing quotients

For an externally well-founded transitive presentation of the ground
universe, projection supplies an inclusion V[H] → V[K]. The smaller
extension really contains the collapse of its union and the induced G.
The membership criterion is stated after applying this inclusion, so
no type-level identification of two different quotient spaces is made.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace

universe u
variable {M N : Structure.{u}} {a : Parameters M}
    (C : M.Models ZFC) {K H : M.Domain → Prop} {P R Q S : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "T" => extension_l M (ZFC.models_zf_l C) Q S Q H
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem ProjectedLow.inclusion (wf : WellFounded M.mem)
    (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ X Y, Entry_d M X Y S ↔
      M.mem X Q ∧ M.mem Y Q ∧ EndExt M a.delta (V_d I) X Y)
    (oh : Cond_order_d M Q S Q) (hg : Generic_d M Q S Q H)
    {e : M.Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ b, M.mem b x ∧ e b = y)
    (ground : ∀ x, Gval_d M P R P K x (e x)) :
    ∃ i : (T).Domain → (E).Domain, Function.Injective i ∧
      (∀ x y, (E).mem y (i x) ↔ ∃ b, (T).mem b x ∧ i b = y) ∧
      ∀ x y, Gval_d M Q S Q H x y → i y = e x := by
  obtain ⟨_, val⟩ := proj.in_extension C data side gen carrier order inj full ground
  exact RankTransfer.realize Z (preserves_zf_l (side.cond_order C) Z gen) oh hg e inj full val wf

variable {e : M.Domain → N.Domain} {U Y B π σ d L W f g : N.Domain}
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (nb : Nonempty {x // N.mem x B}) (na : Nonempty {x // M.mem x a.thetaRank})
local notation "D" => rt_model_l B nb
local notation "V" => rt_model_l a.thetaRank na

/- Any full inclusion of the projected extension, fixing the old
check names, sends its actual union to the low trace. -/
include h in
theorem CollapsedSide.projected_union_value (n : N.Models ZF) (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (oh : Cond_order_d M Q S Q) (hg : Generic_d M Q S Q H)
    (i : (T).Domain → N.Domain)
    (full : ∀ x y, N.mem y (i x) ↔ ∃ b, (T).mem b x ∧ i b = y)
    (fixes : ∀ x y, Gval_d M Q S Q H x y → i y = e x)
    (hl : Trace N U (e a.low) L) :
    ∃ l q, i l = L ∧ i q = e a.tower := by
  obtain ⟨p, hp⟩ := hg.inhabited
  obtain ⟨v, checks, fv, _⟩ := check_map_l oh Z hg hp
  have old x : Gval_d M Q S Q H x (v x) := (gval_check_map_l oh Z hg hp v checks x _).mpr rfl
  obtain ⟨Hval, val, _⟩ := hg.value_set_l Z oh v old
  obtain ⟨l, un⟩ := KP.exists_union (ZF.modelsKP (preserves_zf_l oh Z hg)) Hval
  have read : RealizesUnion M N e H (i l) := by
    intro x
    constructor
    · intro hx
      obtain ⟨b, bl, rfl⟩ := (full l x).mp hx
      obtain ⟨y, yh, by'⟩ := (un b).mp bl
      obtain ⟨X, hX, rfl⟩ := (val _).mp yh
      obtain ⟨a, ax, rfl⟩ := (fv X b).mp by'
      exact ⟨a, ⟨X, hX, ax⟩, (fixes a _ (old a)).symm⟩
    · rintro ⟨a, ⟨X, hx, ax⟩, rfl⟩
      exact (full _ _).mpr ⟨v a, (un _).mpr ⟨v X, (val _).mpr ⟨X, hx, rfl⟩,
        (fv _ _).mpr ⟨a, ax, rfl⟩⟩, fixes a _ (old a)⟩
  exact ⟨l, v a.tower, n.1.eq_of_spec_l read (h.low_realized C data side gen proj hl),
    fixes a.tower _ (old _)⟩

include h in
theorem CollapsedSide.recover_in_low (n : N.Models ZF) (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (oh : Cond_order_d M Q S Q) (hg : Generic_d M Q S Q H)
    (i : (T).Domain → N.Domain) (inj : Function.Injective i)
    (full : ∀ x y, N.mem y (i x) ↔ ∃ b, (T).mem b x ∧ i b = y)
    (fixes : ∀ x y, Gval_d M Q S Q H x y → i y = e x)
    {j : (D).Domain → (V).Domain} (pe : Pe_d (M := D) (N := V) j)
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val)
    (hl : Trace N U (e a.low) L)
    (c : Collapse N L W f g) (cut : ∀ x y, Rd_entry_d x y f ↔ N.mem x L ∧ Rd_entry_d x y π)
    {p : (D).Domain} (jp : (j p).val = a.tower) :
    (∃ A F, (T).TransitiveSet A ∧ i A = W ∧ i F = f) ∧
    (∃ G₀, ∀ x, N.mem x (i G₀) ↔ ∃ b, Induced D V j p b ∧ b.val = x) := by
  obtain ⟨l, q, li, qi⟩ := h.projected_union_value C n data side gen proj oh hg i full fixes hl
  have t := preserves_zf_l oh Z hg
  refine ⟨?_, h.recover_induced nb na Z n data pe graph range hl c cut jp t i inj full li qi⟩
  subst L
  obtain ⟨A, F, tr, _, aw, ff⟩ := recover_collapse i inj full t n c
  exact ⟨A, F, tr, aw, ff⟩

theorem named_preimage (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K)
    {j : (D).Domain → (V).Domain}
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val)
    (x : M.Domain) (hx : x ∈ a.lowNames) : ∃ b, (j b).val = x := by
  have xt := v_transitive_l _ data.middleRank _
    (ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove) _ (data.lowInside x hx)
  obtain ⟨p, hp⟩ := gen.inhabited
  have named := ((side.carrier p).mp (gen.proper p hp).1).2.1 x (a.names_sub x hx)
  obtain ⟨b, hb⟩ := (range ⟨x, xt⟩).mpr ⟨p, hp, named⟩
  exact ⟨b, congrArg Subtype.val hb⟩

section
variable {eK : M.Domain → (extension_l M (ZFC.models_zf_l C) P R P K).Domain}
    {U₀ Y₀ B₀ π₀ σ₀ d₀ : (extension_l M (ZFC.models_zf_l C) P R P K).Domain}
    (hK : CollapsedSide (N := extension_l M (ZFC.models_zf_l C) P R P K) a K eK U₀ Y₀ B₀ π₀ σ₀ d₀)
    (nonempty : Nonempty {x // (extension_l M (ZFC.models_zf_l C) P R P K).mem x B₀})
local notation "D₀" => rt_model_l B₀ nonempty

include hK in
theorem remark_2_16 (wf : WellFounded M.mem) (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d M P R P K) (ground : ∀ x, Gval_d M P R P K x (eK x))
    (proj : ProjectedLow a I K H)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ X Y, Entry_d M X Y S ↔
      M.mem X Q ∧ M.mem Y Q ∧ EndExt M a.delta (V_d I) X Y)
    (oh : Cond_order_d M Q S Q) (hg : Generic_d M Q S Q H)
    {j : (D₀).Domain → (V).Domain} (pe : Pe_d (M := D₀) (N := V) j)
    (graph : ∀ b, Rd_entry_d b.val (eK (j b).val) σ₀)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val) :
    ∃ (i : (T).Domain → (E).Domain) (p : (D₀).Domain) (A G₀ : (T).Domain),
      Function.Injective i ∧
      (∀ x y, (E).mem y (i x) ↔ ∃ b, (T).mem b x ∧ i b = y) ∧
      (∀ x y, Gval_d M Q S Q H x y → i y = eK x) ∧
      (j p).val = a.tower ∧ (T).TransitiveSet A ∧ Rd_entry_d (eK a.low) (i A) π₀ ∧
      (∀ x, unionK M H x ↔ ∃ b : (D₀).Domain, (E).mem b.val (i A) ∧ (j b).val = x) ∧
      (∀ x, (E).mem x (i G₀) ↔ ∃ b, Induced D₀ V j p b ∧ b.val = x) := by
  have n := preserves_zf_l (side.cond_order C) Z gen
  obtain ⟨i, inj, full, fixes⟩ := proj.inclusion C wf data side gen carrier order oh hg
    hK.inj hK.full ground
  obtain ⟨p, jp⟩ := named_preimage C nonempty na data side gen range a.tower
    (by simp [Parameters.lowNames])
  obtain ⟨L, W, f, g, hl, _, pw, _, c, cut, _⟩ := hK.lower
  obtain ⟨⟨A, _, tr, rfl, _⟩, ⟨G₀, code⟩⟩ :=
    hK.recover_in_low C nonempty na n data side gen proj oh hg i inj full fixes pe graph
      range hl c cut jp
  exact ⟨i, p, A, G₀, inj, full, fixes, jp, tr, pw,
    hK.projected_low_ground nonempty na C data side gen proj graph pw, code⟩

end
end UltimateL.CoveringInternal
