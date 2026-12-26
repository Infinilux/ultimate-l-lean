import UltimateL_WoodinGHChangeWitness

/-! Truth transfer with a varying set witness. A family need only agree
on HOD reals. To handle an existential or a failed universal, move to
a different family member, keeping all the previous real arguments. -/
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

def GhFamilyTrace (r T : H.Domain) (R : M.Domain) {k : Nat}
    (v : Fin k → H.Domain) (pin : Rt_form_m k) : Prop :=
  ∀ D, M.MemberSubset D R → Rt_truth_d D R pin (Subtype.val ∘ v) →
    ∀ b, H.mem b r → (H.mem b T ↔ M.mem b.val D)

set_option maxHeartbeats 1600000 in
theorem gh_family_truth {w r T : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R) (hit : GhRealHitAt Z r R)
    {k} {v : Fin k → H.Domain} (vr : ∀ i, H.mem (v i) r) {pin : Rt_form_m k}
    (trace : GhFamilyTrace Z r T R v pin)
    {n} (p : Rt_form_m n) (u : Fin n → H.Domain) (ur : ∀ i, H.mem (u i) r)
    {D : M.Domain} (sub : M.MemberSubset D R) (good : Rt_truth_d D R pin (Subtype.val ∘ v)) :
    Rt_truth_d T r p u ↔ Rt_truth_d D R p (Subtype.val ∘ u) := by
  let e := ghHodIncl Z
  have lift (x) (h : H.mem x r) : M.mem x.val R := real_image Z e.inj e.full W lower upper h
  have push {m} (a : H.Domain) (t : Fin m → H.Domain) :
      Subtype.val ∘ Fin.cases a t = Fin.cases a.val (Subtype.val ∘ t) :=
    funext (Fin.cases rfl (fun _ => rfl))
  induction p generalizing D with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds i => exact trace D sub good _ (ur i)
  | bounded φ cl d =>
    exact (delta0_image_l e.map e.inj e.full d (⟨u,fun _ => T⟩ : Env H _)).trans
      (Formula.closed_env_l φ cl rfl)
  | neg p ih => exact not_congr (ih u ur sub good)
  | conj p q ih jh => exact and_congr (ih u ur sub good) (jh u ur sub good)
  | existsR p ih =>
    constructor
    · rintro ⟨x,xr,h⟩
      have step := (ih (Fin.cases x u) (Fin.cases xr ur) sub good).mp h
      exact ⟨x.val,lift x xr,push x u ▸ step⟩
    · rintro ⟨y,yr,h⟩
      obtain ⟨E,x,er,xr,yes,pass⟩ := gh_change_witness Z hit vr pin u ur p sub yr good h
      exact ⟨x,xr,(ih (Fin.cases x u) (Fin.cases xr ur) er yes).mpr ((push x u).symm ▸ pass)⟩
  | forallR p ih =>
    constructor
    · intro h y yr
      apply Classical.byContradiction
      intro bad
      obtain ⟨E,x,er,xr,yes,miss⟩ :=
        gh_change_witness Z hit vr pin u ur (.neg p) sub yr good bad
      have step := (ih (Fin.cases x u) (Fin.cases xr ur) er yes).mp (h x xr)
      exact miss (push x u ▸ step)
    · intro h x xr
      exact (ih (Fin.cases x u) (Fin.cases xr ur) sub good).mpr ((push x u).symm ▸ h x.val (lift x xr))

#print axioms gh_family_truth
end UltimateL.Intro.RankMarker
