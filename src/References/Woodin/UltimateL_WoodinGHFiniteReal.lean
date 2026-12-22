import UltimateL_WoodinGHTraceReal

/-! The finite list contains just the existential tests and
counterexample tests needed for one formula. We do not require trees
or elementarity for the entire language of HC. -/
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

abbrev GhRealQuery := Σ n : Nat, Rt_form_m (n+1)

def ghRealQueries : {n : Nat} → Rt_form_m n → List GhRealQuery
  | _, .neg p => ghRealQueries p
  | _, .conj p q => ghRealQueries p ++ ghRealQueries q
  | n, .existsR p => ⟨n,p⟩ :: ghRealQueries p
  | n, .forallR p => ⟨n,.neg p⟩ :: ghRealQueries p
  | _, _ => []

def GhFiniteHits (r : H.Domain) (R E : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∀ {n} (p : Rt_form_m (n+1)), (⟨n,p⟩ : GhRealQuery) ∈ qs →
    ∀ v : Fin n → H.Domain, (∀ i, H.mem (v i) r) →
      (∃ y, M.mem y R ∧ Rt_truth_d E R p (Fin.cases y (Subtype.val ∘ v))) →
      ∃ x : H.Domain, H.mem x r ∧ Rt_truth_d E R p (Fin.cases x.val (Subtype.val ∘ v))

private theorem gh_push_real {n} (x : H.Domain) (v : Fin n → H.Domain) :
    Subtype.val ∘ Fin.cases x v = Fin.cases x.val (Subtype.val ∘ v) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem gh_finite_real_truth {w r B : H.Domain} {R E : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R)
    (trace : ∀ b, H.mem b B ↔ H.mem b r ∧ M.mem b.val E)
    {n} (p : Rt_form_m n) (hit : GhFiniteHits Z r R E (ghRealQueries p))
    (v : Fin n → H.Domain) (rv : ∀ i, H.mem (v i) r) :
    Rt_truth_d B r p v ↔ Rt_truth_d E R p (Subtype.val ∘ v) := by
  let e := ghHodIncl Z
  have lift (x) (h : H.mem x r) : M.mem x.val R := real_image Z e.inj e.full W lower upper h
  induction p with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds i => exact (trace _).trans (and_iff_right (rv i))
  | bounded φ cl d =>
    exact (delta0_image_l e.map e.inj e.full d (⟨v,fun _ => B⟩ : Env H _)).trans
      (Formula.closed_env_l φ cl rfl)
  | neg p ih => exact not_congr (ih hit v rv)
  | conj p q ih jh =>
    exact and_congr (ih (fun _ h => hit _ (List.mem_append.mpr (.inl h))) v rv)
      (jh (fun _ h => hit _ (List.mem_append.mpr (.inr h))) v rv)
  | existsR p ih =>
    have step x (xr : H.mem x r) := ih (fun _ h => hit _ (List.mem_cons_of_mem _ h))
      (Fin.cases x v) (Fin.cases xr rv)
    constructor
    · rintro ⟨x,xr,pass⟩
      exact ⟨x.val,lift x xr,gh_push_real Z x v ▸ (step x xr).mp pass⟩
    · intro h
      obtain ⟨x,xr,pass⟩ := hit p (List.mem_cons_self ..) v rv h
      exact ⟨x,xr,(step x xr).mpr ((gh_push_real Z x v).symm ▸ pass)⟩
  | forallR p ih =>
    have step x (xr : H.mem x r) := ih (fun _ h => hit _ (List.mem_cons_of_mem _ h))
      (Fin.cases x v) (Fin.cases xr rv)
    constructor
    · intro h y yr
      apply Classical.byContradiction
      intro bad
      obtain ⟨x,xr,miss⟩ := hit (.neg p) (List.mem_cons_self ..) v rv ⟨y,yr,bad⟩
      exact miss (gh_push_real Z x v ▸ (step x xr).mp (h x xr))
    · intro h x xr
      exact (step x xr).mpr ((gh_push_real Z x v).symm ▸ h x.val (lift x xr))

#print axioms gh_finite_real_truth
end UltimateL.Intro.RankMarker
