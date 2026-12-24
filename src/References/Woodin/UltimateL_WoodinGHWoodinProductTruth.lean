import UltimateL_WoodinGHWoodinProductModel
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # The internal truth sets of varying HODs

Every fixed formula in the *actual* HOD[p_i], with arbitrary finitely many
internal sections as parameters, has its exact set of true indices in the
ambient ZF model. A second syntax permits a varying HOD witness not yet
represented by a section. Thus the ultrafilter is never asked to decide a
non-internal subset of the index set. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
variable {I P F : M.Domain}

private noncomputable def slot {n d} (j : Fin n) : Term (n+d) := .bound (j.castAdd d)

private noncomputable def gather {n d} (i : Term d) (graphs : Fin n → Term d)
    (body : Formula 1 (n+d)) : Formula 1 d :=
  rb_exists_m (.conj (rb_conj_m fun j => rd_entry0_m (i.rename (Fin.natAdd n))
    (slot j) ((graphs j).rename (Fin.natAdd n))) body)

private theorem gather_closed {n d} {i : Term d} {gs : Fin n → Term d} {φ : Formula 1 (n+d)}
    (hi : i.freeSupport = []) (hg : ∀ j, (gs j).freeSupport = []) (hc : φ.FreeClosed) :
    (gather i gs φ).FreeClosed := by
  apply (rb_exists_closed_l _).mpr
  exact ⟨(rb_conj_closed_l _).mpr fun j => rd_entry0_m_freeClosed _ _ _
    (by simpa using hi) rfl (by simpa using hg j),hc⟩

include Z in
private theorem gather_read {n d} (η : Env M d) (i : Term d) (graphs : Fin n → Term d)
    (v : Fin n → M.Domain) (φ : Formula 1 (n+d))
    (exactRow : ∀ j x, Rd_entry_d (i.eval η) x ((graphs j).eval η) ↔ x=v j) :
    Formula.satisfies η (gather i graphs φ) ↔
      Formula.satisfies (⟨Fin.addCases v η.bound,η.free⟩ : Env M (n+d)) φ := by
  simp only [gather,rb_exists_sat_l,Formula.satisfies_conj_iff,rb_conj_sat_l,rd_entry0_sat_l Z.1,
    rb_old_eval_l,slot,Term.eval_bound,Fin.addCases_left,exactRow]
  constructor
  · rintro ⟨v',agree,h⟩
    exact (funext agree) ▸ h
  · intro h
    exact ⟨v,fun _ => rfl,h⟩

noncomputable def param (p : Fn0_d I P F) (i : Index I) : M.Domain :=
  Classical.choose (p.2.1 i.val i.property)

theorem param_entry (p : Fn0_d I P F) (i : Index I) : Rd_entry_d i.val (param p i) F :=
  (Classical.choose_spec (p.2.1 i.val i.property)).2

noncomputable def atRow (p : Fn0_d I P F) (i : Index I) (s : Section I F) :
    (hb_model_l Z (param p i)).Domain :=
  ⟨val s i,s.hod i.val _ _ (param_entry p i) (val_entry s i)⟩

/-- Environment with real parameter values, not a syntactic replacement for
the varying relative HOD structure. The distinguished section supplies values
for unused free-variable names; the input formula is always free-closed. -/
noncomputable def localEnv (p : Fn0_d I P F) (i : Index I) {n}
    (a : Fin n → Section I F) (o : Section I F) : Env (hb_model_l Z (param p i)) n :=
  ⟨fun j => atRow Z p i (a j),fun _ => atRow Z p i o⟩

private def graphTerms {n d} (r : Term d) (g : Fin n → Term d) : Fin (n+1) → Term d := Fin.cases r g

private noncomputable def tab {n} (a : Fin n → Section I F) : Env M (n+1) :=
  ⟨Fin.cases F (fun j => (a j).graph),fun _ => I⟩

private noncomputable def values (p : Fn0_d I P F) (i : Index I) {n}
    (a : Fin n → Section I F) : Fin (n+1) → M.Domain :=
  Fin.cases (param p i) (fun j => val (a j) i)

include Z in
private theorem row_graph (p : Fn0_d I P F) (i : Index I) {n} (a : Fin n → Section I F) :
    ∀ (j : Fin (n+1)) x, Rd_entry_d i.val x ((tab a).bound j) ↔ x=values p i a j := by
  refine Fin.cases ?_ (fun j => ?_)
  · intro x
    exact ⟨fun ix => (fn0_function_l K p).1.2 i.val x _ ix (param_entry p i),
      fun e => e.symm ▸ param_entry p i⟩
  · intro x
    exact ⟨fun ix => (value_eq Z (a j) ix).symm, fun e => e.symm ▸ val_entry (a j) i⟩

private noncomputable def atTest {n} (φ : Formula 1 n) (hc : φ.FreeClosed) : UnarySchema (n+1) :=
  ⟨Definitional.ClosedFormula.of_open
    (gather .newest (fun j : Fin (n+1) => .bound j.succ)
      (ha_rel_m false φ (slot (0 : Fin (n+1))) (fun j => slot j.succ)))
    (gather_closed rfl (fun _ => rfl) (ha_rel_closed_l false φ hc _ _ rfl (fun _ => rfl)))⟩

include Z in
theorem internal_truth {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (params : Fn0_d I P F)
    (a : Fin n → Section I F) (o : Section I F) :
    ∃ T, M.MemberSubset T I ∧ ∀ i : Index I, M.mem i.val T ↔
      Formula.satisfies (localEnv Z params i a o) φ := by
  obtain ⟨T,read⟩ := ZF.separation_exists_d Z (atTest φ hc) (tab a) I
  refine ⟨T,fun i h => ((read i).mp h).1,fun i => (read _).trans ((and_iff_right i.property).trans ?_)⟩
  simp only [atTest,schema_eval]
  apply (gather_read Z ((tab a).push i.val) .newest (fun j : Fin (n+1) => .bound j.succ)
    (values params i a) _ (row_graph Z params i a)).trans
  apply ha_rel_sat_l Z false (param params i) φ hc (localEnv Z params i a o)
  · simp [slot,values,Env.push,fin_cases]
  · intro j
    simp [slot,values,localEnv,atRow,Env.push,fin_cases]

private noncomputable def witnessTest {n} (φ : Formula 1 (n+1)) (hc : φ.FreeClosed) :
    BinarySchema (n+1) :=
  let m := n+1
  let w : Term ((n+1)+(n+1+2)) := (Definitional.Term.newest : Term (n+1+2)).rename (Fin.natAdd m)
  let p : Term ((n+1)+(n+1+2)) := slot (0 : Fin (n+1))
  ⟨Definitional.ClosedFormula.of_open
    (gather (.bound 1) (fun j : Fin (n+1) => .bound j.succ.succ)
      (.conj (ha_m false p w) (ha_rel_m false φ p (Fin.cases w (fun j => slot j.succ)))))
    (gather_closed rfl (fun _ => rfl) (by
      change (ha_m false p w).FreeClosed ∧ (ha_rel_m false φ p (Fin.cases w (fun j => slot j.succ))).FreeClosed
      exact ⟨ha_closed_l false _ _ rfl rfl,ha_rel_closed_l false φ hc _ _ rfl (Fin.cases rfl (fun _ => rfl))⟩))⟩

/-- A single object-language binary schema reads the existential matrix at
all coordinates for every proposed witness, before choosing any witness. -/
theorem witness_schema {n} (φ : Formula 1 (n+1)) (hc : φ.FreeClosed) (params : Fn0_d I P F)
    (a : Fin n → Section I F) (o : Section I F) :
    ∃ ψ : BinarySchema (n+1), ∃ η : Env M (n+1), ∀ (i : Index I) (x : M.Domain),
      ψ.denote η i.val x ↔ ∃ hx : Hb_d (param params i) x,
        Formula.satisfies ((localEnv Z params i a o).push ⟨x,hx⟩) φ := by
  refine ⟨witnessTest φ hc,tab a,fun i x => ?_⟩
  simp only [witnessTest,schema_eval]
  apply (gather_read Z (((tab a).push i.val).push x) (.bound 1) (fun j : Fin (n+1) => .bound j.succ.succ)
    (values params i a) _ (row_graph Z params i a)).trans
  rw [Formula.satisfies_conj_iff,ha_sat_l Z.1]
  have pe : (slot (d:=n+1+2) (0 : Fin (n+1))).eval
      ⟨Fin.addCases (values params i a) (((tab a).push i.val).push x).bound,
        (((tab a).push i.val).push x).free⟩ = param params i := by simp [slot,values]
  simp only [rb_old_eval_l,Definitional.Term.eval_newest,pe]
  constructor
  · rintro ⟨hx,yes⟩
    refine ⟨hx,(ha_rel_sat_l Z false (param params i) φ hc ((localEnv Z params i a o).push ⟨x,hx⟩)
      _ _ _ pe (Fin.cases ?_ (fun j => ?_))).mp yes⟩
    · simp only [Fin.cases_zero,rb_old_eval_l,Definitional.Term.eval_newest]; rfl
    · simp [slot,values,localEnv,atRow,Env.push,fin_cases]; cases j; rfl
  · rintro ⟨hx,yes⟩
    refine ⟨hx,(ha_rel_sat_l Z false (param params i) φ hc ((localEnv Z params i a o).push ⟨x,hx⟩)
      _ _ _ pe (Fin.cases ?_ (fun j => ?_))).mpr yes⟩
    · simp only [Fin.cases_zero,rb_old_eval_l,Definitional.Term.eval_newest]; rfl
    · simp [slot,values,localEnv,atRow,Env.push,fin_cases]; cases j; rfl

#print axioms internal_truth
#print axioms witness_schema
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
