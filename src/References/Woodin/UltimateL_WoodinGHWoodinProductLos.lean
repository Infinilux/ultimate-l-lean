import UltimateL_WoodinGHWoodinProductWitness

/-! # Full Łoś and ZFC for the actual varying-HOD product in ZF

All formulas of the library's first-order set language are covered, including
its extensional equality and subset atoms. The quotient is not computed using
extra functions of a metatheoretic universe. The ambient model only satisfies
ZF; each local relative HOD satisfies ZFC. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {I U P F : M.Domain}

noncomputable def productEnv (u : IsFilter_d (ℳ:=M) I U) {n} (a : Fin n → Section I F)
    (o : Section I F) : Env (model Z u F) n :=
  ⟨fun j => germ u (a j),fun _ => germ u o⟩

private def termRep {n} (a : Fin n → Section I F) (o : Section I F) : Term n → Section I F
  | .bound j => a j
  | .free _ => o

private theorem term_out (u : IsFilter_d (ℳ:=M) I U) {n} (a : Fin n → Section I F)
    (o : Section I F) (t : Term n) :
    t.eval (productEnv Z u a o) = germ u (termRep a o t) := by cases t <;> rfl

private theorem term_row (params : Fn0_d I P F) (i : Index I) {n} (a : Fin n → Section I F)
    (o : Section I F) (t : Term n) :
    t.eval (localEnv Z params i a o) = atRow Z params i (termRep a o t) := by cases t <;> rfl

private theorem push_out (u : IsFilter_d (ℳ:=M) I U) {n} (a : Fin n → Section I F) (o f : Section I F) :
    (productEnv Z u a o).push (germ u f) = productEnv Z u (Fin.cases f a) o := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩

private theorem push_row (params : Fn0_d I P F) (i : Index I) {n}
    (a : Fin n → Section I F) (o f : Section I F) :
    (localEnv Z params i a o).push (atRow Z params i f) = localEnv Z params i (Fin.cases f a) o := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩

private theorem local_sub (params : Fn0_d I P F) (i : Index I) (f g : Section I F) :
    (hb_model_l Z (param params i)).MemberSubset (atRow Z params i f) (atRow Z params i g) ↔
      M.MemberSubset (val f i) (val g i) :=
  ⟨fun h x hx => h ⟨x,ha_trans_l (atRow Z params i f).property hx⟩ hx,fun h x hx => h x.val hx⟩

private theorem germ_eq (u : IsFilter_d (ℳ:=M) I U) (f g : Section I F) :
    germ u f = germ u g ↔ Large I U (fun i => val f i = val g i) :=
  ⟨Quotient.exact (s := germRel u F),fun h => Quotient.sound (s := germRel u F) h⟩

private theorem changeL {p q : Index I → Prop} (eq : ∀ i, p i ↔ q i) :
    Large I U p ↔ Large I U q :=
  ⟨fun h => large_mono h (fun i => (eq i).mp),fun h => large_mono h (fun i => (eq i).mpr)⟩

/-- For every formula and any finite tuple of actual internal sections of the varying HODs,
truth in the quotient is equivalent to truth almost everywhere in the actual HOD rows. -/
theorem los (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed) (a : Fin n → Section I F) (o : Section I F) :
    Formula.satisfies (productEnv Z u.1 a o) φ ↔
      Large I U (fun i => Formula.satisfies (localEnv Z params i a o) φ) := by
  induction φ with
  | falsum =>
    simp only [Formula.satisfies_falsum_iff]
    exact (large_constant u False).symm
  | truth =>
    simp only [Formula.satisfies_truth_iff]
    exact (large_constant u True).symm
  | mem s t =>
    simp only [Formula.satisfies_mem_iff,term_out,term_row]
    exact read_mem Z u.1 _ _
  | atom r hr ts =>
    cases r with
    | extensionalEq =>
      rw [Formula.satisfies_atom_extensionalEq_iff,term_out,term_out]
      have eq₀ : (model Z u.1 F).SameMembers (germ u.1 (termRep a o (ts 0))) (germ u.1 (termRep a o (ts 1))) ↔
          germ u.1 (termRep a o (ts 0)) = germ u.1 (termRep a o (ts 1)) :=
        ⟨(extensional Z params u).eq_of_same_members _ _,fun e => e ▸ fun _ => Iff.rfl⟩
      refine eq₀.trans ((germ_eq u.1 _ _).trans (changeL (fun i => ?_)))
      rw [Formula.satisfies_atom_extensionalEq_iff,term_row,term_row]
      exact ⟨fun e => (show atRow Z params i (termRep a o (ts 0)) =
        atRow Z params i (termRep a o (ts 1)) from Subtype.ext e) ▸ fun _ => Iff.rfl,
        fun h => congrArg Subtype.val ((hb_model_zf_l Z (param params i)).1.eq_of_same_members _ _ h)⟩
    | subset =>
      rw [Formula.satisfies_atom_subset_iff,term_out,term_out]
      refine (subset_iff Z params u _ _).trans (changeL (fun i => ?_))
      rw [Formula.satisfies_atom_subset_iff,term_row,term_row]
      exact (local_sub Z params i _ _).symm
  | neg φ ih =>
    simp only [Formula.satisfies_neg_iff]
    rw [ih hc a]
    exact boolean_step u (decides Z φ hc params u a o) (decides Z φ hc params u a o) (fun x _ => ¬x)
  | conj φ ψ ih jh =>
    simp only [Formula.satisfies_conj_iff]
    rw [ih hc.1 a,jh hc.2 a]
    exact boolean_step u (decides Z φ hc.1 params u a o) (decides Z ψ hc.2 params u a o) And
  | disj φ ψ ih jh =>
    simp only [Formula.satisfies_disj_iff]
    rw [ih hc.1 a,jh hc.2 a]
    exact boolean_step u (decides Z φ hc.1 params u a o) (decides Z ψ hc.2 params u a o) Or
  | imp φ ψ ih jh =>
    simp only [Formula.satisfies_imp_iff]
    rw [ih hc.1 a,jh hc.2 a]
    exact boolean_step u (decides Z φ hc.1 params u a o) (decides Z ψ hc.2 params u a o) (fun x y => x → y)
  | iff φ ψ ih jh =>
    simp only [Formula.satisfies_iff_iff]
    rw [ih hc.1 a,jh hc.2 a]
    exact boolean_step u (decides Z φ hc.1 params u a o) (decides Z ψ hc.2 params u a o) Iff
  | existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    rw [exists_step Z φ hc params u a o]
    constructor
    · rintro ⟨x,h⟩
      revert h
      refine Quotient.inductionOn x (fun f h => ⟨f,?_⟩)
      change Formula.satisfies ((productEnv Z u.1 a o).push (germ u.1 f)) φ at h
      rw [push_out] at h
      exact large_mono ((ih hc (Fin.cases f a)).mp h) (fun i t => (push_row Z params i a o f).symm ▸ t)
    · rintro ⟨f,h⟩
      refine ⟨germ u.1 f,?_⟩
      rw [push_out]
      exact (ih hc (Fin.cases f a)).mpr (large_mono h (fun i t => push_row Z params i a o f ▸ t))
  | forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      have negRows := (decides Z (.forallE φ) hc params u a o).resolve_left (by
        simpa only [Formula.satisfies_forall_iff] using no)
      have bad := large_mono negRows (fun i ni => (show ∃ x, ¬Formula.satisfies ((localEnv Z params i a o).push x) φ from
        Classical.not_forall.mp (fun all => ni ((Formula.satisfies_forall_iff _ _).mpr all))))
      obtain ⟨f,ff⟩ := (exists_step Z (.neg φ) hc params u a o).mp
        (large_mono bad (fun i q => q.imp fun x t => (Formula.satisfies_neg_iff _ _).mpr t))
      have yes := h (germ u.1 f)
      rw [push_out] at yes
      have both := large_and u.1 ((ih hc (Fin.cases f a)).mp yes) ff
      obtain ⟨i,hi,ni⟩ := large_inhabited u both
      exact (Formula.satisfies_neg_iff _ _).mp ni ((push_row Z params i a o f).symm ▸ hi)
    · intro h x
      refine Quotient.inductionOn x (fun f => ?_)
      change Formula.satisfies ((productEnv Z u.1 a o).push (germ u.1 f)) φ
      rw [push_out]
      exact (ih hc (Fin.cases f a)).mpr (large_mono h (fun i t => push_row Z params i a o f ▸ t (atRow Z params i f)))

/-- The whole actual product satisfies ZFC, not merely ZF or its finite
fragments, although the ambient universe is only assumed to satisfy ZF. -/
theorem model_zfc (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) :
    (model Z u.1 F).Models ZFC := by
  refine ⟨extensional Z params u,fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro free
  obtain ⟨o⟩ := section_nonempty Z I F
  let a : Fin 0 → Section I F := Fin.elim0
  have allRows : Large I U (fun i => Formula.satisfies (localEnv Z params i a o) s.formula) := by
    refine ⟨I,u.1.2.1,fun i _ => ?_⟩
    apply (lr_env_congr_l s.formula s.freeClosed _ _ (fun j => j.elim0)).mp
    exact (Structure.satisfiesSentence_iff _ s).mp ((hb_model_zfc_l Z (param params i)).2 s hs)
      (localEnv Z params i a o).free
  exact (lr_env_congr_l s.formula s.freeClosed _ _ (fun i => i.elim0)).mp
    ((los Z params u s.formula s.freeClosed a o).mpr allRows)

#print axioms los
#print axioms model_zfc
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
