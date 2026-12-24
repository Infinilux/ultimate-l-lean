import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! The non-externally-well-founded version of checked-name forcing truth
needed in Woodin 1.63, (5.3) to (5.4). This uses the actual internal name
quotient and the native check map, not the externally well-founded
extension in the existing weak-model checked-force theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theorem gh_woodin_checked_forces_internal {P O b : M.Domain}
    (ord : Cond_order_d M P O b) {n : Nat}
    (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    {G : M.Domain → Prop} (gen : Generic_d M P O b G) :
    (∃ q, G q ∧ Check_forces_at_d P O b q φ v) ↔
      ∃ j : M.Domain → (extension_l M Z P O b G).Domain,
        (∀ a, Gval_d M P O b G a (j a)) ∧
        Formula.satisfies ⟨j ∘ v,fun _ => j P⟩ φ := by
  constructor
  · rintro ⟨q,qG,_,_,c,p,cP,pP,qc,qp,t,checks,force⟩
    have cG := gen.upward q c qG cP qc
    have pG := gen.upward q p qG pP qp
    obtain ⟨j,check,_,_⟩ := check_map_l ord Z gen cG
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z cP P
    let ρ : Env M n := ⟨t,fun _ => s⟩
    let η : Env (extension_l M Z P O b G) n := ⟨j ∘ v,fun _ => j P⟩
    have vals : Env_val_d Z ρ η := by
      intro a
      cases a with
      | bound i => exact check (v i) (t i) (checks i)
      | free i => exact check P s cs
    have force' : Forces_d M P O b φ ρ p :=
      (forces_env_l Z.1 φ fc ⟨t,fun _ => P⟩ ρ (fun _ => rfl) p).mp force
    exact ⟨j,fun a => (gval_check_map_l ord Z gen cG j check a (j a)).mpr rfl,
      (forcing_truth_l ord Z gen φ fc ρ η vals).mp ⟨p,pG,force'⟩⟩
  · rintro ⟨j,ground,truth⟩
    obtain ⟨c,cG⟩ := gen.inhabited
    have cP := (gen.proper c cG).1
    obtain ⟨t,checks⟩ := Classical.axiomOfChoice (fun i : Fin n =>
      (zf_check_l M Z cP (v i)).imp fun t ht => ht.1)
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z cP P
    obtain ⟨k,ck,_,_⟩ := check_map_l ord Z gen cG
    have eq a : k a = j a :=
      (gval_check_map_l ord Z gen cG k ck a (j a)).mp (ground a)
    let ρ : Env M n := ⟨t,fun _ => s⟩
    let η : Env (extension_l M Z P O b G) n := ⟨j ∘ v,fun _ => j P⟩
    have vals : Env_val_d Z ρ η := by
      intro a
      cases a with
      | bound i =>
        change Qval_d M P O b G (t i) (j (v i))
        exact eq (v i) ▸ ck (v i) (t i) (checks i)
      | free i =>
        change Qval_d M P O b G s (j P)
        exact eq P ▸ ck P s cs
    obtain ⟨p,pG,force⟩ := (forcing_truth_l ord Z gen φ fc ρ η vals).mpr truth
    obtain ⟨q,qG,qc,qp⟩ := gen.directed c p cG pG
    have force' : Forces_d M P O b φ ⟨t,fun _ => P⟩ p :=
      (forces_env_l Z.1 φ fc ρ ⟨t,fun _ => P⟩ (fun _ => rfl) p).mp force
    exact ⟨q,qG,(gen.proper q qG).1,(gen.proper q qG).2,c,p,cP,
      (gen.proper p pG).1,qc,qp,t,checks,force'⟩

/-- If every nonzero condition gives the checked forcing statement,
every actual generic extension satisfies its literal ground-parameter
instance (including its original Boolean code). -/
theorem gh_woodin_all_checked_forces_sound {P O b : M.Domain}
    (ord : Cond_order_d M P O b) {n : Nat}
    (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    {G : M.Domain → Prop} (gen : Generic_d M P O b G)
    (force : ∀ q, M.mem q P → q ≠ b → Check_forces_at_d P O b q φ v) :
    ∃ j : M.Domain → (extension_l M Z P O b G).Domain,
      (∀ a, Gval_d M P O b G a (j a)) ∧
      Formula.satisfies ⟨j ∘ v,fun _ => j P⟩ φ := by
  obtain ⟨q,hq⟩ := gen.inhabited
  exact (gh_woodin_checked_forces_internal Z ord φ fc v gen).mp
    ⟨q,hq,force q (gen.proper q hq).1 (gen.proper q hq).2⟩

#print axioms gh_woodin_checked_forces_internal
#print axioms gh_woodin_all_checked_forces_sound
end UltimateL.Intro.RankMarker
