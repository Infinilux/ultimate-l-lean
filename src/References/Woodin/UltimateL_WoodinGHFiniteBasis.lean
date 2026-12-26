import UltimateL_WoodinGHRealPin

/-! A finite relational version of the low basis principle. The input
is a sentence with a unary real predicate and one distinguished real.
The extra relations are definitional extensions by a finite list of
real formulas. The hypothesis mentions neither HOD nor witnesses in
a smaller universe. It is kept separate from the unary basis statement. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def ghPrepend {α : Type} {k : Nat} (v : Fin k → α) :
    {n : Nat} → (Fin n → α) → Fin (k+n) → α
  | 0, _ => v
  | _+1, u => Fin.cases (u 0) (ghPrepend v (fun i => u i.succ))

theorem gh_prepend_all {α : Type} {k n} {v : Fin k → α} {u : Fin n → α}
    {P : α → Prop} (hv : ∀ i, P (v i)) (hu : ∀ i, P (u i)) : ∀ i, P (ghPrepend v u i) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact Fin.cases (hu 0) (ih (u := fun i => u i.succ) (fun i => hu i.succ))

/-- For each relation, the defining formula is fixed before any of
its arguments are supplied. Only its positive definition is needed. -/
def GhSigmaRows {k} (R E : M.Domain) (v : Fin k → M.Domain) (qs : List GhRealQuery) : Prop :=
  ∀ {n} (p : Rt_form_m (n+1)), (⟨n,p⟩ : GhRealQuery) ∈ qs →
    ∃ θ : Rt_form_m (k+n+1), ∀ u : Fin n → M.Domain, (∀ i, M.mem (u i) R) →
      ∀ y, M.mem y R → (Rt_truth_d E R p (Fin.cases y u) ↔
        ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R θ (Fin.cases y (ghPrepend v u)))

def GhFiniteBasisAt (R : M.Domain) : Prop :=
  ∀ {k} (v : Fin k → M.Domain), (∀ i, M.mem (v i) R) →
    ∀ (φ : Rt_form_m (k+1)) (qs : List GhRealQuery),
    (∃ E y, M.MemberSubset E R ∧ M.mem y R ∧ Rt_truth_d E R φ (Fin.cases y v)) →
    ∃ E y, M.MemberSubset E R ∧ M.mem y R ∧ Rt_truth_d E R φ (Fin.cases y v) ∧
      GhSigmaAt R v (fun x => M.mem x E) ∧ GhSigmaAt R v (fun x => ¬ M.mem x E) ∧
      GhSigmaAt R v (fun x => x = y) ∧ GhSigmaRows R E v qs

def GhFiniteBasis : Prop := GhForRelative fun {L} _ R => GhFiniteBasisAt (M := L) R

/-- The second application uses no extra relations. Its output is a
real in the required section, with a Σ²₁ definition of its singleton. -/
theorem gh_hits_of_sigma_rows {w r : H.Domain} {R E : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R)
    (basis : GhFiniteBasisAt (M := M) R)
    {k} {v : Fin k → M.Domain} (vr : ∀ i, M.mem (v i) R) (vo : ∀ i, Od_d (v i))
    {qs : List GhRealQuery} (rows : GhSigmaRows R E v qs) :
    GhFiniteHits Z r R E qs := by
  intro n p mem u ur ne
  let e := ghHodIncl Z
  have up (i) : M.mem (u i).val R := real_image Z e.inj e.full W lower upper (ur i)
  let t := ghPrepend v (Subtype.val ∘ u)
  have tr : ∀ i, M.mem (t i) R := gh_prepend_all (P := fun x => M.mem x R) vr up
  have tod : ∀ i, Od_d (t i) :=
    gh_prepend_all (P := fun x => Od_d x) vo (fun i => hod_od_l (u i).property)
  obtain ⟨θ,read⟩ := rows p mem
  obtain ⟨a,ar,pass⟩ := ne
  obtain ⟨D,sub,hit⟩ := (read (Subtype.val ∘ u) up a ar).mp pass
  obtain ⟨F,b,fr,br,seen,_,_,pin,_⟩ := basis t tr θ [] ⟨D,a,sub,ar,hit⟩
  have od := gh_od_of_real_pin Z upper br tod pin
  let x : H.Domain := ⟨b,gh_hod_real_of_od Z upper br od⟩
  have xr := (lower.2 x).mpr (fn0_function_l (ZF.modelsKP W)
    ((rq_fn_image_l W Z e.map e.inj e.full w w x).mpr
      (fn0_of_function_l (ZF.modelsKP Z) ((upper.2 b).mp br))))
  exact ⟨x,xr,(read (Subtype.val ∘ u) up b br).mpr ⟨F,fr,seen⟩⟩

theorem gh_choose_finite_rows {x f g R : M.Domain} (basis : GhFiniteBasisAt (M := M) R)
    (vs : ∀ j, M.mem ([x,f,g].get j) R) (φ : Rt_form_m 3) (qs : List GhRealQuery)
    (ne : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R φ (fun i => [x,f,g].get i)) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R φ (fun i => [x,f,g].get i) ∧
      GhDelta21 R x f g E ∧ GhSigmaRows R E (fun i => [x,f,g].get i) qs := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have pass (E y : M.Domain) :
      Rt_truth_d E R (kc_rt_rename_m φ Fin.succ) (Fin.cases y v) ↔ Rt_truth_d E R φ v :=
    (kc_rt_rename_truth_l φ Fin.succ E R (Fin.cases y v)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R φ) (show (Fin.cases y v) ∘ Fin.succ = v from funext fun _ => rfl)))
  obtain ⟨D,sub,yes⟩ := ne
  obtain ⟨E,y,er,_,hit,pos,neg,_,rows⟩ :=
    basis v vs (kc_rt_rename_m φ Fin.succ) qs ⟨D,x,sub,vs 0,(pass D x).mpr yes⟩
  have cv (t : M.Domain → Prop) (h : GhSigmaAt R v t) : GhSigma21 R x f g t := by
    obtain ⟨ψ,read⟩ := h
    refine ⟨ψ,fun b br => (read b br).trans (exists_congr fun F => and_congr Iff.rfl ?_)⟩
    have eq : Fin.cases b v = fun i => [b,x,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    exact Iff.of_eq (congrArg (Rt_truth_d F R ψ) eq)
  exact ⟨E,er,(pass E y).mp hit,⟨cv _ pos,cv _ neg⟩,rows⟩

theorem gh_real_basis_of_finite_basis (basis : GhFiniteBasis) : GhRealBasisPrinciple := by
  intro V C count pc ω R A S real sub ub t D φ x f g vs ne
  obtain ⟨E,er,hit,low,_⟩ := gh_choose_finite_rows (basis V C count pc real sub ub t) vs φ [] ne
  exact ⟨E,er,hit,low⟩

#print axioms gh_hits_of_sigma_rows
#print axioms gh_choose_finite_rows
#print axioms gh_real_basis_of_finite_basis
end UltimateL.Intro.RankMarker
