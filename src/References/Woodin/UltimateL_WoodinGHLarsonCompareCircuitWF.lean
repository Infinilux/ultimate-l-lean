import UltimateL_WoodinGHLarsonCompareCircuit

/-! Genuine well-foundedness of the comparison circuit. In a set of
bad nodes take the least stage; the sole same-stage obstruction is
transported to one of the two genuine source well-founded relations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhLarsonCmpStageHit / ghLarsonCmpStageHit_m (A δ k) in M using Z, I :=
  ⟪∃ p ∈ A, ∃ a ∈ δ, ∃ b ∈ δ, GhLarsonCmpAddress(k,a,b,p)⟫

set_predicate GhLarsonCmpCopyHit / ghLarsonCmpCopyHit_m (A k a b) in M using Z, I :=
  ⟪∃ p ∈ A, GhLarsonCmpAddress(k,a,b,p)⟫

set_option maxHeartbeats 2600000 in
theorem gh_larson_cmp_circuit_wf
    {t : Env M 8} {w B δ Words Q T H₀ H₁ L F₀ F₁ X H L' F' : M.Domain}
    (mono : ∀ i j, i<j → M.mem (t.bound i) (t.bound j))
    (inj : Function.Injective t.bound)
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (wf₀ : Wf_rel_d T H₀) (wf₁ : Wf_rel_d T H₁)
    (types₀ : ∀ a b, Rd_entry_d a b H₀ → M.mem a T ∧ M.mem b T)
    (types₁ : ∀ a b, Rd_entry_d a b H₁ → M.mem a T ∧ M.mem b T) :
    Wf_rel_d X H := by
  intro A sub nz
  obtain ⟨p,pa⟩ := nz
  obtain ⟨k,kb,a,ad,b,bd,pab⟩ := (g.grid p).mp (sub p pa)
  obtainₛ C,cc := ⟪k ∈ B | GhLarsonCmpStageHit(A,δ,k)⟫
  obtain ⟨l,lc,lmin⟩ := KP.mem_minimal_exists_d K
    ⟨k,(cc k).mpr ⟨kb,p,pa,a,ad,b,bd,pab⟩⟩
  obtain ⟨lb,q,qa,c,cd,d,dd,qcd⟩ := (cc l).mp lc
  have prev {p c d : M.Domain} (pc : GhLarsonCmpAddress Z l c d p)
      {s : M.Domain} (sa : M.mem s A) (sp : Rd_entry_d s p H) :
      ∃ b, M.mem b δ ∧ GhLarsonCmpAddress Z (t.bound 0) c b s ∧ l=t.bound 0 ∧
        ((c=t.bound 0 ∧ Rd_entry_d b d H₀) ∨ (c=t.bound 1 ∧ Rd_entry_d b d H₁)) := by
    obtain ⟨k,kb,a,ad,b,bd,l',_,c',_,d',_,sab,pc',wire⟩ := (g.edges s p).mp sp
    obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z pc pc'
    rcases gh_larson_cmp_wire_stage mono wire with lt|⟨rfl,lk,rfl,h⟩
    · exact (lmin k ((cc k).mpr ⟨kb,s,sa,a,ad,b,bd,sab⟩) lt).elim
    · exact ⟨b,bd,sab,lk,h⟩
  by_cases no : ¬∃ s, M.mem s A ∧ Rd_entry_d s q H
  · exact ⟨q,qa,fun s sa sq => no ⟨s,sa,sq⟩⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨s,sa,sq⟩ := Classical.not_not.mp no
  obtain ⟨b,_,_,lk,kind⟩ := prev qcd sa sq
  have ne : t.bound 0 ≠ t.bound 1 := fun e => (by decide : (0 : Fin 8) ≠ 1) (inj e)
  have lower (G : M.Domain) (good : Wf_rel_d T G) (dt : M.mem d T)
      (select : ∀ x y, ((c=t.bound 0 ∧ Rd_entry_d x y H₀) ∨ (c=t.bound 1 ∧ Rd_entry_d x y H₁))
        → Rd_entry_d x y G)
      (dom : ∀ x y, Rd_entry_d x y G → M.mem x T) :
      ∃ p, M.mem p A ∧ ∀ r, M.mem r A → ¬ Rd_entry_d r p H := by
    obtainₛ D,read := ⟪a ∈ T | GhLarsonCmpCopyHit(A,l,c,a)⟫
    obtain ⟨a,ad',amin⟩ := good D (fun u ud => ((read u).mp ud).1)
      ⟨d,(read d).mpr ⟨dt,q,qa,qcd⟩⟩
    obtain ⟨_,p,pa,pc⟩ := (read a).mp ad'
    refine ⟨p,pa,?_⟩
    intro r ra rp
    obtain ⟨b,_,rb,_,k⟩ := prev pc ra rp
    have h := select b a k
    exact amin b ((read b).mpr ⟨dom b a h,r,ra,lk.symm ▸ rb⟩) h
  rcases kind with ⟨c0,bd⟩|⟨c1,bd⟩
  · exact fail (lower H₀ wf₀ (types₀ b d bd).2
      (fun a b h => h.elim And.right (fun e => (ne (c0.symm.trans e.1)).elim))
      (fun a b h => (types₀ a b h).1))
  · exact fail (lower H₁ wf₁ (types₁ b d bd).2
      (fun a b h => h.elim (fun e => (ne (e.1.symm.trans c1)).elim) And.right)
      (fun a b h => (types₁ a b h).1))

#print axioms gh_larson_cmp_circuit_wf
end UltimateL.Intro.RankMarker
