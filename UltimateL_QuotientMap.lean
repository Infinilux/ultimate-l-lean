import UltimateL_ReadProject

/-!
# Concrete inverse map from the extension collapse to ground VΘ

The uncollapsed range is exactly the trace of ⋃K. The target is the
original structure restricted to VΘ, not the extension's own VΘ. In
particular the map below does not use a fictitious elementary embedding
of the whole ground universe into its forcing extension.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim

universe u
variable {M N : Structure.{u}} {a : Parameters M} {K : M.Domain → Prop}
    {e : M.Domain → N.Domain} {U Y B π σ d : N.Domain}
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (nb : Nonempty {x // N.mem x B}) (na : Nonempty {x // M.mem x a.thetaRank})
local notation "D" => rt_model_l B nb
local notation "V" => rt_model_l a.thetaRank na

include h in
theorem CollapsedSide.inverse_embedding :
    ∃ j : (D).Domain → (V).Domain, Pe_d (M := D) (N := V) j ∧
      (∀ b, Rd_entry_d b.val (e (j b).val) σ) ∧
      (∀ b x, j b = x ↔ Rd_entry_d (e x.val) b.val π) ∧
      (∀ x, (∃ b, j b = x) ↔ unionK M K x.val) := by
  have c := h.collapse
  have preimage (b : (D).Domain) : ∃ x : (V).Domain, Rd_entry_d b.val (e x.val) σ := by
    obtain ⟨y, hy, by'⟩ := c.inverse.2.1 _ b.property
    obtain ⟨x, hx, rfl⟩ := (h.full a.thetaRank y).mp (h.elementary.1 y hy)
    exact ⟨⟨x, hx⟩, by'⟩
  obtain ⟨j, graph⟩ := Classical.axiomOfChoice preimage
  have images b := (c.converse _ _).mp (graph b)
  have iff₀ (b : (D).Domain) (x : (V).Domain) :
      j b = x ↔ Rd_entry_d (e x.val) b.val π :=
    ⟨fun eq => eq ▸ images b, fun g => Subtype.ext (h.inj (c.iso.injective _ _ _ (images b) g))⟩
  refine ⟨j, ?_, graph, iff₀, ?_⟩
  · intro n φ hc ρ
    obtain ⟨ψ, read⟩ := read_project.{u} φ hc
    let r := imageRel M N e a.relation
    let z : Fin n → M.Domain := fun i => (j (ρ.bound i)).val
    have hπ := c.sat r ψ (fun i => e (z i)) (fun i => (ρ.bound i).val)
      (fun i => images (ρ.bound i))
    have middle := h.elementary.2 ψ (fun i => e (z i))
      (fun i => (c.iso.function.bound_l (images (ρ.bound i))).1)
    exact (read (CollapsedRel N r π) ρ).symm.trans (hπ.symm.trans (middle.trans
      ((sat_image h.inj h.full a.relation a.thetaRank ψ z).trans
        (read a.relation (image_env_l (M := D) (N := V) j ρ)))))
  · intro x
    constructor
    · rintro ⟨b, eq⟩
      have xy := (c.iso.function.bound_l ((iff₀ b x).mp eq)).1
      obtain ⟨y, hy, ey⟩ := (h.realized _).mp ((h.middle _).mp xy).1
      exact h.inj ey ▸ hy
    · intro hx
      have xy := (h.middle _).mpr ⟨(h.realized _).mpr ⟨_, hx, rfl⟩,
        (h.full a.thetaRank _).mpr ⟨_, x.property, rfl⟩⟩
      obtain ⟨b, hb, xb⟩ := c.iso.function.2.1 _ xy
      exact ⟨⟨b, hb⟩, (iff₀ _ x).mpr xb⟩

include h in
theorem CollapsedSide.named_delta :
    N.mem d B ∧ M.mem a.delta a.thetaRank :=
  ⟨(h.collapse.iso.function.bound_l h.height).2,
    (image_member_l e h.inj h.full).mp
      (h.elementary.1 _ (h.collapse.iso.function.bound_l h.height).1)⟩

include h in
theorem CollapsedSide.inverse_cut {j : (D).Domain → (V).Domain}
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ) :
    (j ⟨d, h.named_delta.1⟩).val = a.delta :=
  h.inj (h.collapse.inverse_eq (graph _) ((h.collapse.converse _ _).mpr h.height))

include h in
theorem CollapsedSide.inverse_low {j : (D).Domain → (V).Domain}
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    {W : N.Domain} (pw : Rd_entry_d (e a.low) W π) (x : (V).Domain) :
    (∃ b, N.mem b.val W ∧ j b = x) ↔ unionK M K x.val ∧ M.mem x.val a.low := by
  constructor
  · rintro ⟨b, bw, rfl⟩
    have g := (h.collapse.converse _ _).mp (graph b)
    have yi := (h.collapse.iso.function.bound_l g).1
    obtain ⟨y, ky, eq⟩ := (h.realized _).mp ((h.middle _).mp yi).1
    exact ⟨h.inj eq ▸ ky, (image_member_l e h.inj h.full).mp
      ((h.collapse.iso.member _ _ _ _ g pw).mpr bw)⟩
  · rintro ⟨hx, xl⟩
    have xy := (h.middle _).mpr ⟨(h.realized _).mpr ⟨_, hx, rfl⟩,
      (h.full a.thetaRank _).mpr ⟨_, x.property, rfl⟩⟩
    obtain ⟨b, hb, xb⟩ := h.collapse.iso.function.2.1 _ xy
    exact ⟨⟨b, hb⟩, (h.collapse.iso.member _ _ _ _ xb pw).mp
      ((image_member_l e h.inj h.full).mpr xl),
      Subtype.ext (h.inj (h.collapse.inverse_eq (graph _) ((h.collapse.converse _ _).mpr xb)))⟩

end UltimateL.CoveringInternal
