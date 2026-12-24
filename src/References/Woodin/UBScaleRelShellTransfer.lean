import UBScaleQueryFactor
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
theorem SmallReflectedShell.relative_l {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ Φ v α V d S P c R σ)
    (hw : M.IsOmega w) {m} (φ : Formula 1 m) (hc : φ.FreeClosed)
    (mem : (⟨m,φ,hc⟩ : Lr_formula) ∈ Φ)
    (ρ η : Env M m) (inside : ∀ i, M.mem (ρ.bound i) P)
    (images : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) σ) :
    Formula.satisfies (ρ.push P) (lr_rel_m φ .newest (fun i => .bound i.succ)) ↔
      Formula.satisfies η φ := by
  let L := smdl_structure_l I (R := R) h.model.1.2.1
  obtain ⟨u,up⟩ := h.model.1.2.1
  let a : Env L m := ⟨fun i => ⟨ρ.bound i,inside i⟩,fun _ => ⟨u,up⟩⟩
  exact (lr_rel_decode_l I h.model.1 h.model.2 h.transitive φ hc a
    (ρ.push P) .newest (fun i => .bound i.succ) rfl (fun i => rfl)).trans
    (h.formula_l C hw φ hc mem a η images)

/-- The shell collapse seen in the actual generic tower has the old
ground shell as its checked image. Any finite tuple in that collapsed
shell therefore has genuine old representatives. Relativization is
Delta0, so the relative formula in the tower reads through both full
checked maps back to the exact finite-reflected ground predicate.
No ZFC model assumption on the shell itself is used. -/
theorem reflected_shell_relative_transfer {N E : Structure.{u}}
    {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ Φ v α V d S P c R σ)
    (hw : M.IsOmega w) (e : CheckedMap M E) (π : CheckedMap N E)
    {B : N.Domain} (copy : π.map B=e.map P)
    {m} (φ : Formula 1 m) (hc : φ.FreeClosed)
    (mem : (⟨m,φ,hc⟩ : Lr_formula) ∈ Φ)
    (ρ : Env N m) (inside : ∀ i, N.mem (ρ.bound i) B) :
    ∃ a η : Env M m, (∀ i, M.mem (a.bound i) P ∧ e.map (a.bound i)=π.map (ρ.bound i)) ∧
      (∀ i, Rd_entry_d (a.bound i) (η.bound i) σ) ∧
      (Formula.satisfies (ρ.push B) (lr_rel_m φ .newest (fun i => .bound i.succ)) ↔
        Formula.satisfies η φ) := by
  have reps i : ∃ x, M.mem x P ∧ e.map x = π.map (ρ.bound i) :=
    (e.full P (π.map (ρ.bound i))).mp (copy ▸ ((π.full B (π.map (ρ.bound i))).mpr ⟨_,inside i,rfl⟩))
  let a : Env M m := ⟨fun i => Classical.choose (reps i),fun _ => P⟩
  have old i := Classical.choose_spec (reps i)
  have im i : ∃ y, Rd_entry_d (a.bound i) y σ := by
    obtain ⟨y,_,xy⟩ := h.map.1.1.2.2 (a.bound i) (old i).1
    exact ⟨y,xy⟩
  let η : Env M m := ⟨fun i => Classical.choose (im i),fun _ => P⟩
  have map i := Classical.choose_spec (im i)
  let ψ := lr_rel_m φ (.newest : Term (m+1)) (fun i => .bound i.succ)
  have pd : ψ.IsDelta0 := lr_rel_delta_l _ _ _
  have pc : ψ.FreeClosed := lr_rel_closed_l _ hc _ _ rfl (fun _ => rfl)
  have eq : ∀ i, (image_env_l π.map (ρ.push B)).bound i =
      (image_env_l e.map (a.push P)).bound i :=
    Fin.cases copy (fun i => (old i).2.symm)
  refine ⟨a,η,old,map,(delta0_image_l π.map π.inj π.full pd (ρ.push B)).trans ?_⟩
  refine (Formula.closed_env_l ψ pc (funext eq)).trans ?_
  exact (delta0_image_l e.map e.inj e.full pd (a.push P)).symm.trans
    (h.relative_l C hw φ hc mem a η (fun i => (old i).1) map)

/-- The same bridge with an already chosen tuple of old representatives.
This is used repeatedly for a fixed name and all of its digit queries. -/
theorem reflected_shell_relative_fixed {N E : Structure.{u}}
    {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ Φ v α V d S P c R σ)
    (hw : M.IsOmega w) (e : CheckedMap M E) (π : CheckedMap N E)
    {B : N.Domain} (copy : π.map B=e.map P)
    {m} (φ : Formula 1 m) (hc : φ.FreeClosed)
    (mem : (⟨m,φ,hc⟩ : Lr_formula) ∈ Φ)
    (ρ : Env N m) (a η : Env M m)
    (inside : ∀ i, M.mem (a.bound i) P)
    (copies : ∀ i, e.map (a.bound i) = π.map (ρ.bound i))
    (images : ∀ i, Rd_entry_d (a.bound i) (η.bound i) σ) :
    Formula.satisfies (ρ.push B) (lr_rel_m φ .newest (fun i => .bound i.succ)) ↔
      Formula.satisfies η φ := by
  let ψ := lr_rel_m φ (.newest : Term (m+1)) (fun i => .bound i.succ)
  have pd : ψ.IsDelta0 := lr_rel_delta_l _ _ _
  have pc : ψ.FreeClosed := lr_rel_closed_l _ hc _ _ rfl (fun _ => rfl)
  have eq : ∀ i, (image_env_l π.map (ρ.push B)).bound i =
      (image_env_l e.map (a.push P)).bound i :=
    Fin.cases copy (fun i => (copies i).symm)
  exact (delta0_image_l π.map π.inj π.full pd (ρ.push B)).trans
    ((Formula.closed_env_l ψ pc (funext eq)).trans
      ((delta0_image_l e.map e.inj e.full pd (a.push P)).symm.trans
        (h.relative_l C hw φ hc mem a η inside images)))

#print axioms reflected_shell_relative_fixed
#print axioms SmallReflectedShell.relative_l
#print axioms reflected_shell_relative_transfer
end UltimateL.HODSeat.UBScaleSource

