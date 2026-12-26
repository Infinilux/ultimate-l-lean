import UBScaleGenericSignedName
import UBScaleCollapseQueries
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
noncomputable def richShellSuite (φ : Formula 1 3) (hc : φ.FreeClosed) : List Lr_formula :=
  ⟨6,nr_base0_m,nr_base0_closed_l⟩ :: shellQuerySuite φ hc

variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w)

include C h in
theorem richShell_restrict : SmallReflectedShell C w T κ δ Vδ (shellQuerySuite φ hc) v α V d S P c R σ :=
  ⟨h.rank,h.limit,(fun q hq=>h.reflect q (List.mem_cons_of_mem _ hq)),h.target,h.model,
    h.transitive,h.small,h.towerRank,h.map,h.seed,h.fixed,h.params⟩

include C h hw in
theorem richShell_base_read_l {Q Qr b τ p : M.Domain}
    (fix : ∀ x, x=Q ∨ x=Qr ∨ x=w ∨ x=b ∨ x=τ ∨ x=p → M.mem x T) :
    Nr_base_d P Q Qr w b τ p ↔ ∃ t, Check_d M b w t ∧ Fn_name_d M Q Qr Q p t t τ := by
  let aa : Fin 6 → M.Domain := fun i=>[Q,Qr,w,b,τ,p].get i
  have aT : ∀ i, M.mem (aa i) T := Fin.cases (fix Q (by simp)) (Fin.cases (fix Qr (by simp)) (Fin.cases (fix w (by simp))
    (Fin.cases (fix b (by simp)) (Fin.cases (fix τ (by simp)) (Fin.cases (fix p (by simp)) (fun i=>i.elim0))))))
  let ρ : Env M 6 := ⟨aa,fun _=>P⟩
  have refl : shellSat P nr_base0_m aa ↔ Formula.satisfies ρ nr_base0_m :=
    h.relative_l C hw nr_base0_m nr_base0_closed_l (by simp [richShellSuite])
      ρ ρ (fun i=>h.seed _ (aT i)) (fun i=>h.fixed _ (aT i))
  exact (nr_root_shellSat (X:=P) (Q:=Q) (T:=Qr) (ω:=w) (b:=b) (τ:=τ) (p:=p)).trans
    (refl.trans (nr_base_native_l Z.1 ρ))

include C h hw in
theorem richShell_sign_read_l {Q Qr b τ p a₀ a : M.Domain}
    (fix : ∀ x, x=Q ∨ x=Qr ∨ x=w ∨ x=b ∨ x=τ ∨ x=p → M.mem x T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ) (sign : Bool) :
    S3_check_d (signedQueryForce_m φ sign) P Q Qr w a₀ b τ p ↔
      Formula.satisfies (⟨fun i=>[Q,Qr,w,a,b,τ,p].get i,fun _=>b⟩ : Env M 7) (signedQueryForce_m φ sign) := by
  let ρ' : Env M 7 := ⟨fun i=>[Q,Qr,w,a₀,b,τ,p].get i,fun _=>P⟩
  let η' : Env M 7 := ⟨fun i=>[Q,Qr,w,a,b,τ,p].get i,fun _=>b⟩
  have inside : ∀ i, M.mem (ρ'.bound i) P := Fin.cases (h.seed Q (fix Q (by simp))) (Fin.cases (h.seed Qr (fix Qr (by simp)))
    (Fin.cases (h.seed w (fix w (by simp))) (Fin.cases aP (Fin.cases (h.seed b (fix b (by simp)))
      (Fin.cases (h.seed τ (fix τ (by simp))) (Fin.cases (h.seed p (fix p (by simp))) (fun i=>i.elim0)))))))
  have images : ∀ i, Rd_entry_d (ρ'.bound i) (η'.bound i) σ := Fin.cases (h.fixed Q (fix Q (by simp))) (Fin.cases (h.fixed Qr (fix Qr (by simp)))
    (Fin.cases (h.fixed w (fix w (by simp))) (Fin.cases aσ (Fin.cases (h.fixed b (fix b (by simp)))
      (Fin.cases (h.fixed τ (fix τ (by simp))) (Fin.cases (h.fixed p (fix p (by simp))) (fun i=>i.elim0)))))))
  have rel : shellSat P (signedQueryForce_m φ sign) ρ'.bound ↔ Formula.satisfies η' (signedQueryForce_m φ sign) :=
    h.relative_l C hw (signedQueryForce_m φ sign) (signedQueryForce_closed φ hc sign)
      (List.mem_cons_of_mem _ (shellSuite_sign φ hc sign)) ρ' η' inside images
  exact (s3_root_shellSat (signedQueryForce_closed φ hc sign) (X:=P) (Q:=Q) (T:=Qr) (ω:=w) (a:=a₀) (b:=b) (τ:=τ) (p:=p)).trans rel

include C h hw in
theorem richShell_root_l {Q Qr b τ p a₀ a t : M.Domain}
    (fix : ∀ x, x=Q ∨ x=Qr ∨ x=w ∨ x=b ∨ x=τ ∨ x=p → M.mem x T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
    (chk : Check_d M b w t) (name : Fn_name_d M Q Qr Q p t t τ)
    (sign : Bool)
    (force : Formula.satisfies (⟨fun i=>[Q,Qr,w,a,b,τ,p].get i,fun _=>b⟩ : Env M 7) (signedQueryForce_m φ sign)) :
    Nr_base_d P Q Qr w b τ p ∧ S3_check_d (signedQueryForce_m φ sign) P Q Qr w a₀ b τ p :=
  ⟨(richShell_base_read_l C h hw (Q:=Q) (Qr:=Qr) (b:=b) (τ:=τ) (p:=p) fix).mpr ⟨t,chk,name⟩,
    (richShell_sign_read_l C h hw (Q:=Q) (Qr:=Qr) (b:=b) (τ:=τ) (p:=p) (a₀:=a₀) (a:=a) fix aP aσ sign).mpr force⟩

include C h hw in
theorem richShell_row_l {Q Qr b τ i y p : M.Domain}
    (fix : ∀ x, x=Q ∨ x=Qr ∨ x=b ∨ x=τ ∨ x=i ∨ x=y ∨ x=p → M.mem x T) :
    Nr_edge_d P Q Qr b τ i y p ↔ Nentry_d Q Qr Q b τ i y p := by
  let aa : Fin 7 → M.Domain := fun l=>[Q,Qr,b,τ,i,y,p].get l
  have aT : ∀ l, M.mem (aa l) T := Fin.cases (fix Q (by simp)) (Fin.cases (fix Qr (by simp))
    (Fin.cases (fix b (by simp)) (Fin.cases (fix τ (by simp)) (Fin.cases (fix i (by simp))
      (Fin.cases (fix y (by simp)) (Fin.cases (fix p (by simp)) (fun j=>j.elim0)))))))
  let ρ : Env M 7 := ⟨aa,fun _=>P⟩
  let L := smdl_structure_l I (R:=R) h.model.1.2.1
  let mk x (hx : M.mem x T) : L.Domain := ⟨x,h.seed x hx⟩
  have refl := h.relative_l C hw shellRow_m shellRow_closed (List.mem_cons_of_mem _ (shellSuite_row φ hc))
    ρ ρ (fun l=>h.seed _ (aT l)) (fun l=>h.fixed _ (aT l))
  exact (nr_digit_shellSat Z h.model h.transitive
    (mk Q (fix Q (by simp))) (mk Qr (fix Qr (by simp))) (mk b (fix b (by simp))) (mk τ (fix τ (by simp)))
    (mk i (fix i (by simp))) (mk y (fix y (by simp))) (mk p (fix p (by simp)))).trans
    (refl.trans (nentry_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

#print axioms richShell_restrict
#print axioms richShell_base_read_l
#print axioms richShell_sign_read_l
#print axioms richShell_root_l
#print axioms richShell_row_l
end UltimateL.HODSeat.UBScaleSource
