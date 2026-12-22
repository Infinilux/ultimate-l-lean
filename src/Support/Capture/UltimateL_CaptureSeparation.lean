import UltimateL_CapturePresentation

/-!
# Separation and least witnesses for external expanded formulas

The syntax used by `Elem` is translated to YesMetaZFC schemas. This
allows us to use M's own Separation and coded well-order, without
assuming that its order is well founded in Lean.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

noncomputable def setFormula : {n m : Nat} → Form n → (Fin n → Fin m) →
    Fin m → Fin m → Formula 1 m
  | _,_,.eq i j, σ, _, _ => Formula.extensionalEq (.bound (σ i)) (.bound (σ j))
  | _,_,.mem i j, σ, _, _ => .mem (.bound (σ i)) (.bound (σ j))
  | _,_,.rel i j, σ, _, w => Formula.orderedPairMem kpair_convention_l
      (.bound (σ i)) (.bound (σ j)) (.bound w)
  | _,_,.neg φ, σ, a, w => .neg (setFormula φ σ a w)
  | _,_,.conj φ ψ, σ, a, w => .conj (setFormula φ σ a w) (setFormula ψ σ a w)
  | _,_,.ex φ, σ, a, w => .existsE (.conj (.mem .newest (.bound a.succ))
      (setFormula φ (liftVar σ) a.succ w.succ))

theorem setFormula_closed (φ : Form n) (σ : Fin n → Fin m) (a w : Fin m) :
    (setFormula φ σ a w).FreeClosed := by
  induction φ generalizing m with
  | mem => exact ⟨rfl,rfl⟩
  | eq | rel => simp -implicitDefEqProofs [setFormula]
  | neg φ ih => exact ih σ a w
  | conj φ ψ ih jh => exact ⟨ih σ a w, jh σ a w⟩
  | ex φ ih => exact ⟨⟨rfl,rfl⟩,ih (liftVar σ) a.succ w.succ⟩

theorem setFormula_sat (K : M.Models KP) (φ : Form n) (σ : Fin n → Fin m) (a w : Fin m)
    (ρ : Env M m) : Formula.satisfies ρ (setFormula φ σ a w) ↔
      Sat M (fun x y => Rd_entry_d x y (ρ.bound w)) (ρ.bound a) φ
        (fun i => ρ.bound (σ i)) := by
  induction φ generalizing m with
  | eq i j => exact Formula.satisfies_extensionalEq_iff_eq K.1 ρ (.bound (σ i)) (.bound (σ j))
  | mem i j => exact Formula.satisfies_mem_iff ρ (.bound (σ i)) (.bound (σ j))
  | rel i j =>
    exact Formula.satisfies_orderedPairMem_iff (kp_pair_l K) ρ (.bound (σ i)) (.bound (σ j)) (.bound w)
  | neg φ ih => exact not_congr (ih σ a w ρ)
  | conj φ ψ ih jh => exact and_congr (ih σ a w ρ) (jh σ a w ρ)
  | ex φ ih =>
    rw [setFormula, Formula.satisfies_exists_iff, Sat]
    apply exists_congr
    intro x
    rw [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, ih]
    have hx : (fun i => (ρ.push x).bound (liftVar σ i)) =
        push x (fun i => ρ.bound (σ i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [liftVar,push_succ,Env.push,fin_cases_succ]
    rw [hx]
    simp only [Definitional.Term.newest,Definitional.Term.eval,Env.push,fin_cases_succ]
    rfl

local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem Presented.separate (Z : M.Models ZF) {P : (Fin 1 → M.Domain) → Prop}
    (h : Presented M rd(W) A X P) (U : M.Domain) :
    ∃ G, ∀ x, M.mem x G ↔ M.mem x U ∧ P (fun _ => x) := by
  obtain ⟨k,a,_,c⟩ := h
  let ρ : Env M (k+2) := ⟨push A (push W a),fun _ => U⟩
  obtain ⟨φ,e⟩ := c (k+3) (fun _ => 0) (fun i => i.succ.succ.succ)
  let ψ : UnarySchema (k+2) := ⟨closedₛ[setFormula_closed φ id 1 2] (setFormula φ id 1 2)⟩
  obtain ⟨G,hg⟩ := ZF.separation_exists_d Z ψ ρ U
  refine ⟨G,fun x => (hg x).trans (and_congr Iff.rfl ?_)⟩
  rw [UnarySchema.denote_iff]
  simp only [ψ,Definitional.ClosedFormula.erase_of_open,setFormula_sat (ZF.modelsKP Z)]
  have hp : ∀ i, (ρ.push x).bound i.succ.succ.succ = a i := by
    intro i
    simp only [ρ,Env.push,fin_cases_succ,push_succ]
  exact e (ρ.push x).bound hp

theorem Presented.least (Z : M.Models ZF)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W A)
    {P : (Fin 1 → M.Domain) → Prop} (h : Presented M rd(W) A X P)
    (ne : ∃ x, M.mem x A ∧ P (fun _ => x)) :
    ∃ x, definableIn M rd(W) A X x ∧ P (fun _ => x) := by
  obtain ⟨G,hg⟩ := h.separate Z A
  obtain ⟨u,ua,pu⟩ := ne
  obtain ⟨x,hx,least⟩ := wo.least G (fun z hz => ((hg z).mp hz).1)
    ⟨u,(hg _).mpr ⟨ua,pu⟩⟩
  obtain ⟨xa,px⟩ := (hg x).mp hx
  have minPres := h.conj (((h.reindex (fun _ => (0 : Fin 2))).conj
    (Presented.ofSat (.rel 0 1))).ex.neg)
  refine ⟨x,minPres.unique_value xa ⟨px,?_⟩ ?_,px⟩
  · rintro ⟨y,ya,py,less⟩
    change Rd_entry_d y x W at less
    rcases least y ((hg y).mpr ⟨ya,py⟩) with hxy | hxy
    · cases Z.1.eq_of_same_members _ _ hxy
      exact wo.linear.2.1.1 _ xa less
    · exact wo.linear.2.1.1 _ xa (wo.linear.2.1.2 x xa y ya x xa hxy less)
  · rintro y ya ⟨py,minimal⟩
    rcases least y ((hg _).mpr ⟨ya,py⟩) with hxy | hxy
    · exact (Z.1.eq_of_same_members _ _ hxy).symm
    · exact (minimal ⟨x,xa,px,hxy⟩).elim

/-- A model-internal realization of the set of all uniquely definable
values with parameters in U. -/
def Dcl (M : Structure.{u}) (r : M.Domain → M.Domain → Prop)
    (A U H : M.Domain) : Prop := ∀ x, M.mem x H ↔ definableIn M r A U x

namespace Dcl
variable {H : M.Domain}

theorem base (d : Dcl M r A U H) (ua : Sub M U A) : Sub M U H :=
  fun _ hx => (d _).mpr (paramDcl ua hx)

theorem ambient (d : Dcl M r A U H) : Sub M H A := by
  intro x hx
  obtain ⟨_,_,_,_,ha,_⟩ := (d _).mp hx
  exact ha

theorem minimal (d : Dcl M r A U H) (e : Elem M r A Y) (uy : Sub M U Y) :
    Sub M H Y := by
  intro x hx
  obtain ⟨k,φ,a,ha,xa,sat,uniq⟩ := (d x).mp hx
  exact mem_of_definable e ⟨k,φ,a,fun i => uy _ (ha i),xa,sat,uniq⟩

theorem elementary (d : Dcl M rd(W) A U H) (Z : M.Models ZF)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W A) : Elem M rd(W) A H := by
  apply (tarskiVaught _ _ _ _ d.ambient).mpr
  intro n φ a ha ne
  have pr := (Presented.fixedParams (r := rd(W)) (A := A) φ a ha).overDcl
    (fun x hx => (d x).mp hx)
  obtain ⟨x,hx,sat⟩ := pr.least Z wo ne
  exact ⟨x,(d _).mpr hx,sat⟩

end Dcl
end UltimateL.CaptureModel
