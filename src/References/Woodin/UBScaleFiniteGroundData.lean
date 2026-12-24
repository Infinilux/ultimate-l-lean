import UBScaleFiniteQuerySuite

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N E : Structure.{u}} (C : M.Models ZFC) (WN : N.Models ZF) (WE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (e : CheckedMap M E) (π : CheckedMap N E)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (shellQuerySuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
    {B : N.Domain} (copy : π.map B=e.map P)
    (k : M.Domain → N.Domain) (copies : ∀ x, M.mem x P → π.map (k x)=e.map x)
variable {Q Qr D β p a₀ a τ₀ τ : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
    (bQ : M.mem β Q) (pQ : M.mem p Q)
    (aP : M.mem a₀ P) (tP : M.mem τ₀ P)
    (aσ : Rd_entry_d a₀ a σ) (tσ : Rd_entry_d τ₀ τ σ)
    {H x : N.Domain} (gset : Gset_d (k Q) (k Qr) (k Q) B H)
    (hb : N.mem (k β) H) (hp : N.mem (k p) H)
    (xf : Fn0_d (k w) (k w) x)
local_alias "Gs" => (fun q : M.Domain => E.mem (e.map q) (π.map H))

set_option maxHeartbeats 2000000 in
include WN WE C e π h hw transT copy copies OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf in
theorem finite_shell_ground_data
    (sign : Bool)
    (accepted : shellSat B (signedQueryForce_m φ sign)
      (fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i))
    (named : shellSat B shellName_m (fun i => [k Q,k τ₀].get i))
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (k i) (k j) x ↔ ∃ t, N.mem t H ∧ shellSat B shellRow_m
        (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,t].get l))) :
    Generic_d M Q Qr Q Gs ∧ E.MemberSubset (π.map H) (e.map Q) ∧ Gs β ∧ Gs p ∧
      Formula.satisfies (⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
        (signedQueryForce_m φ sign) ∧ Name_d M Q τ ∧
      Fn0_d (e.map w) (e.map w) (π.map x) ∧
      ∀ i j, M.mem i w → M.mem j w →
        (Rd_entry_d (e.map i) (e.map j) (π.map x) ↔ ∃ t, Gs t ∧ Nentry_d Q Qr Q β τ i j t) := by
  have qP := h.seed Q qT
  have qrP := h.seed Qr qrT
  have wP := h.seed w wT
  have bT := transT Q qT β bQ
  have pT := transT Q qT p pQ
  have bP := h.seed β bT
  have pP := h.seed p pT
  have eqQ := copies Q qP
  have eqQr := copies Qr qrP
  have eqw := copies w wP
  have eqb := copies β bP
  have eqp := copies p pP
  obtain ⟨small,sub⟩ := shell_generic_ground WN WE π Z e OQ h.transitive power
    (h.seed D dT) eqQ eqQr eqQ copy gset
  have gb : Gs β := by
    change E.mem (e.map β) (π.map H)
    rw [← eqb]
    exact (π.full H _).mpr ⟨k β,hb,rfl⟩
  have gp : Gs p := by
    change E.mem (e.map p) (π.map H)
    rw [← eqp]
    exact (π.full H _).mpr ⟨k p,hp,rfl⟩
  have nameτ := (shell_read_name C h hw e π copy k copies qP tP (h.fixed Q qT) tσ).mp named
  have inside x (hx : x=Q ∨ x=Qr ∨ x=w ∨ x=a₀ ∨ x=β ∨ x=τ₀ ∨ x=p) : M.mem x P := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals assumption
  have fixed x (hx : x=Q ∨ x=Qr ∨ x=w ∨ x=β ∨ x=p) : Rd_entry_d x x σ := by
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals apply h.fixed <;> assumption
  have force₀ : Formula.satisfies (⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => P⟩ : Env M 7)
      (signedQueryForce_m φ sign) :=
    (shell_read_signed_force C h hw e π copy k copies
      (Q:=Q) (Qr:=Qr) (a₀:=a₀) (a:=a) (β:=β) (τ₀:=τ₀) (τ:=τ) (p:=p)
      inside fixed aσ tσ sign).mp accepted
  have force : Formula.satisfies (⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
      (signedQueryForce_m φ sign) :=
    (Formula.closed_env_l (signedQueryForce_m φ sign) (signedQueryForce_closed φ hc sign)
      (ρ:=⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => P⟩) (η:=⟨fun i => [Q,Qr,w,a,β,τ,p].get i,fun _ => β⟩) rfl).mp force₀
  have rx : Fn0_d (e.map w) (e.map w) (π.map x) := by
    have fp := checked_function WN WE π (fn0_function_l (ZF.modelsKP WN) xf)
    exact fn0_of_function_l (ZF.modelsKP WE) (eqw ▸ fp)
  have readRows i j (iw : M.mem i w) (jw : M.mem j w) :
      Rd_entry_d (e.map i) (e.map j) (π.map x) ↔ ∃ t, Gs t ∧ Nentry_d Q Qr Q β τ i j t := by
    have iT := transT w wT i iw
    have jT := transT w wT j jw
    have ei := copies i (h.seed i iT)
    have ej := copies j (h.seed j jT)
    have step := (checked_rd_iff WN WE π (k i) (k j) x)
    rw [← ei,← ej]
    refine step.symm.trans ((rows i j iw jw).trans ?_)
    have rowRead t (tQ : M.mem t Q) :
        shellSat B shellRow_m (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,k t].get l) ↔
          Nentry_d Q Qr Q β τ i j t := by
      have tT := transT Q qT t tQ
      apply shell_read_row C h hw e π copy k copies (tσ:=tσ)
      · intro y hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | assumption | (apply h.seed <;> assumption)
      · intro y hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals apply h.fixed <;> assumption
    constructor
    · rintro ⟨r,rH,rel⟩
      have rq := (gset.proper r rH).1
      have qr : E.mem (π.map r) (e.map Q) := eqQ ▸ (π.full (k Q) _).mpr ⟨r,rq,rfl⟩
      obtain ⟨t,tQ,eq⟩ := (e.full Q _).mp qr
      have et := copies t (h.seed t (transT Q qT t tQ))
      have same : k t = r := π.inj (et.trans eq)
      have gt : Gs t := by
        change E.mem (e.map t) (π.map H)
        rw [eq]
        exact (π.full H _).mpr ⟨r,rH,rfl⟩
      exact ⟨t,gt,(rowRead t tQ).mp (same.symm ▸ rel)⟩
    · rintro ⟨t,gt,en⟩
      have tq := (small.proper t gt).1
      have et := copies t (h.seed t (transT Q qT t tq))
      obtain ⟨r,rH,pr⟩ := (π.full H _).mp gt
      have eq : r = k t := π.inj (pr.trans et.symm)
      exact ⟨k t,eq ▸ rH,(rowRead t tq).mpr en⟩
  exact ⟨small,sub,gb,gp,force,nameτ,rx,readRows⟩

#print axioms finite_shell_ground_data
end UltimateL.HODSeat.UBScaleSource

