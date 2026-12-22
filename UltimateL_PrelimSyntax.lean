import UltimateL_PrelimForcing
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Internal.SmallHull

import YesMetaZFC.SetTheory.CumulativeOmega

/-! # Coding the two-relation language of the side conditions
Interpret the pair relation W as a unary predicate on Kuratowski pairs.
An auxiliary graph stores membership off its diagonal and this unary
predicate on the diagonal. Its internal elementarity is the native
YesMetaZFC notion, using *all* formula codes and assignments of M.
Only the implication to ordinary external elementarity is used.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {n : Nat} {ω A W X c R d S : M.Domain}

/-- Read a pure-membership formula in the diagonal coding of an extra
unary predicate. The guard against reverse edges removes the diagonal. -/
noncomputable def guarded (φ : Formula 1 n) : Formula 1 n :=
  spred_core_l (source_core_l φ)

theorem guarded_closed {φ : Formula 1 n} (hc : φ.FreeClosed) : (guarded φ).FreeClosed :=
  spred_core_closed_l _ (source_core_closed_l φ hc)

/-- The binary predicate is carried by a set W of Kuratowski pairs.
A diagonal edge at p says p belongs to W. Equality and membership are
decoded in the underlying membership model, never in the coded graph. -/
noncomputable def Form.compile : {n : Nat} → Form n → Formula 1 n
  | _, .eq i j => guarded (Formula.extensionalEq (.bound i) (.bound j))
  | _, .mem i j => guarded (.mem (.bound i) (.bound j))
  | _, .rel i j => .existsE (.conj (.mem .newest .newest)
      (guarded (kpair_convention_l.code .newest (.bound i.succ) (.bound j.succ))))
  | _, .neg φ => .neg φ.compile
  | _, .conj φ ψ => .conj φ.compile ψ.compile
  | _, .ex φ => .existsE φ.compile

theorem Form.compile_closed (φ : Form n) : φ.compile.FreeClosed := by
  induction φ with
  | eq i j => exact guarded_closed (by simp -implicitDefEqProofs)
  | mem i j => exact guarded_closed ⟨rfl, rfl⟩
  | rel i j => exact ⟨⟨rfl, rfl⟩, guarded_closed (kpair_convention_l.freeClosed_code _ _ _ rfl rfl rfl)⟩
  | neg φ ih | ex φ ih => exact ih
  | conj φ ψ ih jh => exact ⟨ih, jh⟩

variable (h : Spred_d I c A W R)
local notation "L" => smdl_structure_l I (R := R) (And.left (And.right (And.left h)))

theorem guarded_sat (kp : M.Models KP) (ne : Nonempty {x // M.mem x A})
    (ρ : Env L n) (φ : Formula 1 n) :
    Formula.satisfies ρ (guarded φ) ↔
      Formula.satisfies (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l A ne) n) φ :=
  (spred_core_sat_l I kp h ne (source_core_l φ)
    (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l A ne) n)).trans (source_core_sat_l φ _)

theorem push_values (ρ : Env L n) (x : (L).Domain) :
    (fun i => ((ρ.push x).bound i).val) =
      push x.val (fun i => (ρ.bound i).val) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Env.push, fin_cases_succ, push_succ]

theorem Form.compile_sat (kp : M.Models KP) (tr : M.TransitiveSet A)
    (φ : Form n) (ρ : Env L n) :
    Formula.satisfies ρ φ.compile ↔
      Sat M (fun x y => Rd_entry_d x y W) A φ (fun i => (ρ.bound i).val) := by
  have ne : Nonempty {x // M.mem x A} :=
    h.1.2.1.elim fun x hx => ⟨⟨x, hx⟩⟩
  induction φ with
  | eq i j =>
    rw [Form.compile, Sat, guarded_sat I h kp ne, Formula.satisfies_extensionalEq_iff_eq
      (rt_model_ext_l kp.1 tr ne)]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  | mem i j =>
    rw [Form.compile, Sat, guarded_sat I h kp ne, Formula.satisfies_mem_iff]
    rfl
  | rel i j =>
    rw [Form.compile, Sat, Formula.satisfies_exists_iff]
    have read (p : (L).Domain) :
        Formula.satisfies (ρ.push p) (.conj (.mem .newest .newest)
          (guarded (kpair_convention_l.code .newest (.bound i.succ) (.bound j.succ)))) ↔
        M.mem p.val W ∧ KPair_d M p.val (ρ.bound i).val (ρ.bound j).val := by
      rw [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, guarded_sat I h kp ne,
        rt_kpair_formula_l tr ne kp.1]
      apply and_congr (spred_read_l I kp h p.val p.val).1
      simp only [Definitional.Term.eval, Env.push, fin_cases_succ]
      rfl
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.val, ((read p).mp hp).2, ((read p).mp hp).1⟩
    · rintro ⟨p, pair, hp⟩
      exact ⟨⟨p, h.2.1 _ hp⟩, (read _).mpr ⟨hp, pair⟩⟩
  | neg φ ih =>
    rw [Form.compile, Sat, Formula.satisfies_neg_iff]
    exact not_congr (ih ρ)
  | conj φ ψ ih jh =>
    rw [Form.compile, Sat, Formula.satisfies_conj_iff]
    exact and_congr (ih ρ) (jh ρ)
  | ex φ ih =>
    rw [Form.compile, Sat, Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.property, ?_⟩
      rw [← push_values I h ρ x]
      exact (ih (ρ.push x)).mp hx
    · rintro ⟨x, hx, sat⟩
      refine ⟨⟨x, hx⟩, (ih _).mpr ?_⟩
      rw [push_values I h ρ ⟨x, hx⟩]
      exact sat

include h in
/-- Internal elementarity is over all formula codes and all assignments
of M. It implies our external elementarity for standard formulas. The
proof never needs to assume X is transitive, or formula codes standard. -/
theorem elem_of_substructure (zf : M.Models ZF) (hw : M.IsOmega ω) (tr : M.TransitiveSet A)
    (sub : Ssub_d I c d A R X S) (el : Selem_d I ω c d) :
    Elem M (fun x y => Rd_entry_d x y W) A X := by
  apply (tarskiVaught M _ A X sub.subset).mpr
  intro n φ a ha sat
  obtain ⟨u, hu⟩ := sub.target.2.1
  let ρ : Env L n :=
    ⟨fun i => ⟨a i, sub.subset _ (ha i)⟩, fun _ => ⟨u, sub.subset u hu⟩⟩
  let η : Env (smdl_structure_l I (R := S) sub.target.2.1) n :=
    ⟨fun i => ⟨a i, ha i⟩, fun _ => ⟨u, hu⟩⟩
  have big (x : (L).Domain) :
      Formula.satisfies (ρ.push x) φ.compile ↔
      Sat M (fun x y => Rd_entry_d x y W) A φ (push x.val a) := by
    apply (Form.compile_sat I h (ZF.modelsKP zf) tr φ (ρ.push x)).trans
    rw [push_values I h ρ x]
  have se := selem_source_l I zf hw sub el (Form.ex φ).compile
    (Form.ex φ).compile_closed ρ η (fun _ => rfl)
  have truth : Formula.satisfies ρ (Form.ex φ).compile := by
    obtain ⟨x, hx, sx⟩ := sat
    rw [Form.compile, Formula.satisfies_exists_iff]
    exact ⟨⟨x, hx⟩, (big _).mpr sx⟩
  have little := se.mp truth
  rw [Form.compile, Formula.satisfies_exists_iff] at little
  obtain ⟨x, hx⟩ := little
  let y : (L).Domain := ⟨x.val, sub.subset x.val x.property⟩
  have gain := selem_source_l I zf hw sub el φ.compile φ.compile_closed
    (ρ.push y) (η.push x) (fun i => by
      refine Fin.cases rfl (fun k => ?_) i
      simp only [Env.push, fin_cases_succ]
      rfl)
  exact ⟨x.val, x.property, (big y).mp (gain.mpr hx)⟩

set_predicate InternalElem / internalElemFormula (ω A W X) in M using I :=
  ⟪∃ c R d S, Spred_d(c, A, W, R) ∧ ssub_sat_l(c, d, A, R, X, S) ∧ selem_sat_l(ω, c, d)⟫

theorem InternalElem.external (zf : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet A) (hx : InternalElem I ω A W X) :
    Elem M (fun x y => Rd_entry_d x y W) A X := by
  obtain ⟨_, _, _, _, pred, sub, el⟩ := hx
  exact elem_of_substructure I pred zf hw tr sub el

/-- A relation on a limit-rank level, represented by its Kuratowski
graph W, is indeed a subset of that level. W itself need not be an
element of that level. -/
theorem relation_subset (zf : M.Models ZF) {θ : M.Domain} (lim : M.IsLimitOrdinal θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP zf)) θ A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP zf)) W A) :
    Sub M W A := by
  intro p hp
  obtain ⟨x, y, hxy⟩ := rel.1 p hp
  obtain ⟨hx, hy⟩ := rel.2 x y ⟨p, hxy, hp⟩
  exact ZF.v_kpair_mem_l zf lim rank hx hy hxy

end UltimateL.Prelim
