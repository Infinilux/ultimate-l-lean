import UltimateL_WoodinGHDisjointFailures
import UltimateL_WoodinGHSelectorRows

/-! A basis for reals alone. At a real quantifier the set witness may
change. We keep only the atomic answers on the reals of HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Only the projected real must be old. There is no definability
requirement on the set witness, or on any of its sections. -/
def GhRealHitAt (r : H.Domain) (R : M.Domain) : Prop :=
  ∀ {n} (v : Fin n → H.Domain), (∀ i, H.mem (v i) r) →
    ∀ p : Rt_form_m (n+1),
    (∃ D y, M.MemberSubset D R ∧ M.mem y R ∧
      Rt_truth_d D R p (Fin.cases y (Subtype.val ∘ v))) →
    ∃ (D : M.Domain) (y : H.Domain), M.MemberSubset D R ∧ H.mem y r ∧
      Rt_truth_d D R p (Fin.cases y.val (Subtype.val ∘ v))

theorem gh_real_hit_of_finite_basis {w r : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R)
    (basis : GhFiniteBasisAt (M := M) R) : GhRealHitAt Z r R := by
  intro n v vr p h
  let e := ghHodIncl Z
  have up (i) : M.mem (v i).val R := real_image Z e.inj e.full W lower upper (vr i)
  obtain ⟨D,b,sub,br,hit,_,_,pin,_⟩ := basis (Subtype.val ∘ v) up p [] h
  have od := gh_od_of_real_pin Z upper br (fun i => hod_od_l (v i).property) pin
  let y : H.Domain := ⟨b,gh_hod_real_of_od Z upper br od⟩
  have yr := (lower.2 y).mpr (fn0_function_l (ZF.modelsKP W)
    ((rq_fn_image_l W Z e.map e.inj e.full w w y).mpr
      (fn0_of_function_l (ZF.modelsKP Z) ((upper.2 b).mp br))))
  exact ⟨D,y,sub,yr,hit⟩

variable {r : H.Domain} {R : M.Domain} {k : Nat}

theorem gh_change_witness (hit : GhRealHitAt Z r R)
    {v : Fin k → H.Domain} (vr : ∀ i, H.mem (v i) r) (pin : Rt_form_m k)
    {n} (u : Fin n → H.Domain) (ur : ∀ i, H.mem (u i) r) (p : Rt_form_m (n+1))
    {D y : M.Domain} (sub : M.MemberSubset D R) (yr : M.mem y R)
    (good : Rt_truth_d D R pin (Subtype.val ∘ v))
    (pass : Rt_truth_d D R p (Fin.cases y (Subtype.val ∘ u))) :
    ∃ (E : M.Domain) (x : H.Domain), M.MemberSubset E R ∧ H.mem x r ∧
      Rt_truth_d E R pin (Subtype.val ∘ v) ∧
      Rt_truth_d E R p (Fin.cases x.val (Subtype.val ∘ u)) := by
  let a : Fin (k+n) → H.Domain := Fin.addCases (motive := fun _ => H.Domain) v u
  have av (i) : a (Fin.castAdd n i) = v i := by simp [a]
  have au (i) : a (Fin.natAdd k i) = u i := by simp [a]
  have ar (i) : H.mem (a i) r :=
    Fin.addCases (motive := fun j => H.mem (a j) r)
      (fun j => (av j).symm ▸ vr j) (fun j => (au j).symm ▸ ur j) i
  let l : Fin k → Fin (k+n+1) := Fin.succ ∘ Fin.castAdd n
  let j : Fin (n+1) → Fin (k+n+1) := Fin.cases 0 (Fin.succ ∘ Fin.natAdd k)
  let q := Rt_form_m.conj (kc_rt_rename_m pin l) (kc_rt_rename_m p j)
  let vals (b : M.Domain) : Fin (k+n+1) → M.Domain := Fin.cases b (Subtype.val ∘ a)
  have read (E b) : Rt_truth_d E R q (vals b) ↔ Rt_truth_d E R pin (Subtype.val ∘ v) ∧
      Rt_truth_d E R p (Fin.cases b (Subtype.val ∘ u)) := by
    have eq₁ : vals b ∘ l = Subtype.val ∘ v := funext fun i => congrArg Subtype.val (av i)
    have eq₂ : vals b ∘ j = Fin.cases b (Subtype.val ∘ u) :=
      funext (Fin.cases rfl (fun i => congrArg Subtype.val (au i)))
    exact and_congr ((kc_rt_rename_truth_l pin l E R (vals b)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R pin) eq₁)))
      ((kc_rt_rename_truth_l p j E R (vals b)).trans (Iff.of_eq (congrArg (Rt_truth_d E R p) eq₂)))
  obtain ⟨E,x,er,xr,h⟩ := hit a ar q ⟨D,y,sub,yr,(read D y).mpr ⟨good,pass⟩⟩
  exact ⟨E,x,er,xr,(read E x.val).mp h⟩

#print axioms gh_real_hit_of_finite_basis
#print axioms gh_change_witness
end UltimateL.Intro.RankMarker
