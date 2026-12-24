import UBScaleShellGeneric

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N E : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def shellName_m : Formula 1 2 := name_m (.bound 0) (.bound 1)
theorem shellName_closed : shellName_m.FreeClosed := name_m_freeClosed _ _ rfl rfl

noncomputable def shellRow_m : Formula 1 7 :=
  nentry_m (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)
theorem shellRow_closed : shellRow_m.FreeClosed := nentry_m_freeClosed _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def shellQuerySuite (φ : Formula 1 3) (hc : φ.FreeClosed) : List Lr_formula :=
  [⟨7,signedQueryForce_m φ true,signedQueryForce_closed φ hc true⟩,
   ⟨7,signedQueryForce_m φ false,signedQueryForce_closed φ hc false⟩,
   ⟨2,shellName_m,shellName_closed⟩,
   ⟨7,shellRow_m,shellRow_closed⟩]

theorem shellSuite_sign (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool) :
    (⟨7,signedQueryForce_m φ sign,signedQueryForce_closed φ hc sign⟩ : Lr_formula) ∈ shellQuerySuite φ hc := by
  cases sign <;> simp [shellQuerySuite]
theorem shellSuite_name (φ : Formula 1 3) (hc : φ.FreeClosed) :
    (⟨2,shellName_m,shellName_closed⟩ : Lr_formula) ∈ shellQuerySuite φ hc := by simp [shellQuerySuite]
theorem shellSuite_row (φ : Formula 1 3) (hc : φ.FreeClosed) :
    (⟨7,shellRow_m,shellRow_closed⟩ : Lr_formula) ∈ shellQuerySuite φ hc := by simp [shellQuerySuite]

/-- The actual query in the copied transitive shell, with a consistent
set of named ground parameters. -/
noncomputable def shellSat (B : N.Domain) {n} (ψ : Formula 1 n) (params : Fin n → N.Domain) : Prop :=
  Formula.satisfies ((⟨params,fun _ => B⟩ : Env N n).push B)
    (lr_rel_m ψ .newest (fun i => .bound i.succ))

variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed}
    {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (shellQuerySuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w)
    (e : CheckedMap M E) (π : CheckedMap N E)
    {B : N.Domain} (copy : π.map B=e.map P)
    (k : M.Domain → N.Domain) (copies : ∀ x, M.mem x P → π.map (k x)=e.map x)

include C h hw e π copy copies in
theorem shell_query_transport {m} (ψ : Formula 1 m) (closed : ψ.FreeClosed)
    (listed : (⟨m,ψ,closed⟩ : Lr_formula) ∈ shellQuerySuite φ hc)
    (source target : Fin m → M.Domain)
    (inside : ∀ i, M.mem (source i) P)
    (images : ∀ i, Rd_entry_d (source i) (target i) σ) :
    shellSat B ψ (k ∘ source) ↔
      Formula.satisfies (⟨target,fun _ => P⟩ : Env M m) ψ :=
  reflected_shell_relative_fixed C h hw e π copy ψ closed listed
    ⟨k ∘ source,fun _ => B⟩ ⟨source,fun _ => P⟩ ⟨target,fun _ => P⟩ inside
      (fun i => (copies (source i) (inside i)).symm) images

include C h hw e π copy copies in
theorem shell_read_name {Q τ₀ τ : M.Domain}
    (qP : M.mem Q P) (tP : M.mem τ₀ P)
    (qσ : Rd_entry_d Q Q σ) (tσ : Rd_entry_d τ₀ τ σ) :
    shellSat B shellName_m (fun i => [k Q,k τ₀].get i) ↔ Name_d M Q τ := by
  have tr := shell_query_transport C h hw e π copy k copies shellName_m shellName_closed
    (shellSuite_name φ hc) (fun i => [Q,τ₀].get i) (fun i => [Q,τ].get i)
    (Fin.cases qP (Fin.cases tP (fun i => i.elim0)))
    (Fin.cases qσ (Fin.cases tσ (fun i => i.elim0)))
  have eq : k ∘ (fun i : Fin 2 => [Q,τ₀].get i) = fun i => [k Q,k τ₀].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  rw [eq] at tr
  exact tr.trans (name_sat_l M Z.1 ⟨fun i => [Q,τ].get i,fun _ => P⟩ _ _)

include C h hw e π copy copies in
theorem shell_read_signed_force {Q Qr a₀ a β τ₀ τ p : M.Domain}
    (αP : ∀ x, x=Q ∨ x=Qr ∨ x=w ∨ x=a₀ ∨ x=β ∨ x=τ₀ ∨ x=p → M.mem x P)
    (fixed : ∀ x, x=Q ∨ x=Qr ∨ x=w ∨ x=β ∨ x=p → Rd_entry_d x x σ)
    (aσ : Rd_entry_d a₀ a σ) (tσ : Rd_entry_d τ₀ τ σ) (sign : Bool) :
    shellSat B (signedQueryForce_m φ sign) (fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i) ↔
      Formula.satisfies (⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => P⟩ : Env M 7)
        (signedQueryForce_m φ sign) := by
  have inside : ∀ i : Fin 7, M.mem ([Q,Qr,w,a₀,β,τ₀,p].get i) P := Fin.cases (αP Q (by simp)) (Fin.cases (αP Qr (by simp)) (Fin.cases (αP w (by simp)) (Fin.cases (αP a₀ (by simp)) (Fin.cases (αP β (by simp)) (Fin.cases (αP τ₀ (by simp)) (Fin.cases (αP p (by simp)) (fun i => i.elim0)))))))
  have images : ∀ i : Fin 7, Rd_entry_d ([Q,Qr,w,a₀,β,τ₀,p].get i) ([Q,Qr,w,a,β,τ,p].get i) σ :=
    Fin.cases (fixed Q (by simp)) (Fin.cases (fixed Qr (by simp)) (Fin.cases (fixed w (by simp)) (Fin.cases (aσ) (Fin.cases (fixed β (by simp)) (Fin.cases (tσ) (Fin.cases (fixed p (by simp)) (fun i => i.elim0)))))))
  have tr := shell_query_transport C h hw e π copy k copies _ (signedQueryForce_closed φ hc sign)
    (shellSuite_sign φ hc sign) (fun i => [Q,Qr,w,a₀,β,τ₀,p].get i) (fun i => [Q,Qr,w,a,β,τ,p].get i) inside images
  have eq : k ∘ (fun i : Fin 7 => [Q,Qr,w,a₀,β,τ₀,p].get i) =
      fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))
  rw [eq] at tr
  exact tr

include C h hw e π copy copies in
theorem shell_read_row {Q Qr β τ₀ τ i j p : M.Domain}
    (αP : ∀ x, x=Q ∨ x=Qr ∨ x=β ∨ x=τ₀ ∨ x=i ∨ x=j ∨ x=p → M.mem x P)
    (fixed : ∀ x, x=Q ∨ x=Qr ∨ x=β ∨ x=i ∨ x=j ∨ x=p → Rd_entry_d x x σ)
    (tσ : Rd_entry_d τ₀ τ σ) :
    shellSat B shellRow_m (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,k p].get l) ↔
      Nentry_d Q Qr Q β τ i j p := by
  have inside : ∀ l : Fin 7, M.mem ([Q,Qr,β,τ₀,i,j,p].get l) P := Fin.cases (αP Q (by simp)) (Fin.cases (αP Qr (by simp)) (Fin.cases (αP β (by simp)) (Fin.cases (αP τ₀ (by simp)) (Fin.cases (αP i (by simp)) (Fin.cases (αP j (by simp)) (Fin.cases (αP p (by simp)) (fun i => i.elim0)))))))
  have images : ∀ l : Fin 7, Rd_entry_d ([Q,Qr,β,τ₀,i,j,p].get l) ([Q,Qr,β,τ,i,j,p].get l) σ :=
    Fin.cases (fixed Q (by simp)) (Fin.cases (fixed Qr (by simp)) (Fin.cases (fixed β (by simp)) (Fin.cases (tσ) (Fin.cases (fixed i (by simp)) (Fin.cases (fixed j (by simp)) (Fin.cases (fixed p (by simp)) (fun i => i.elim0)))))))
  have tr := shell_query_transport C h hw e π copy k copies _ shellRow_closed
    (shellSuite_row φ hc) (fun l => [Q,Qr,β,τ₀,i,j,p].get l) (fun l => [Q,Qr,β,τ,i,j,p].get l) inside images
  have eq : k ∘ (fun l : Fin 7 => [Q,Qr,β,τ₀,i,j,p].get l) =
      fun l => [k Q,k Qr,k β,k τ₀,k i,k j,k p].get l :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0))))))))
  rw [eq] at tr
  exact tr.trans (nentry_sat_l Z.1 ⟨fun l => [Q,Qr,β,τ,i,j,p].get l,fun _ => P⟩ ..)

#print axioms shell_query_transport
#print axioms shell_read_name
#print axioms shell_read_signed_force
#print axioms shell_read_row
end UltimateL.HODSeat.UBScaleSource

