import UltimateL_WoodinGHWoodinFibreChart
import UltimateL_WoodinGHWoodinLocalParameters
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence

/-! # Actual finite-arity Boolean fibres for the forcing of Woodin 1.58

At every *model-finite* arity n, choose the ordinal-definable stratum of
canonical single-real encodings of n-tuples of the actual ambient reals.
The HOD(p) algebra is the quotient for this exact stratum: a nonzero
condition cannot obtain nonemptiness from a spurious ill-formed code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1500000

set_predicate GhWoodinTupleStratum / ghWoodinTupleStratum_m (w n A) in M using J, Z.1 :=
  ⟪∀ x, x∈A ↔ ∃ R t, baire_sat_l(w,R) ∧ x∈R ∧ fn0_sat_l(n,R,t) ∧ rs_pack_sat_l(w,t,x)⟫

theorem gh_woodin_tuple_stratum {w R : M.Domain} (space : Baire_d J w R) (n : M.Domain) :
    ∃ A, GhWoodinTupleStratum Z w n A ∧ (∀ p, M.IsOrdinal n → Ob_d p A) ∧
      ∀ x, M.mem x A ↔ M.mem x R ∧ ∃ t, Fn0_d n R t ∧ Rs_pack_d J w t x := by
  obtainₛ A,law := ⟪x ∈ R | ∃ t, fn0_sat_l(n,R,t) ∧ rs_pack_sat_l(w,t,x)⟫ using J
  have all : GhWoodinTupleStratum Z w n A := by
    intro x
    refine (law x).trans ⟨fun ⟨xr,t,xt,px⟩ => ⟨R,t,space,xr,xt,px⟩,?_⟩
    rintro ⟨R',t,real,xr,xt,px⟩
    obtain rfl : R'=R := Z.1.eq_of_same_members R' R (fun x => (real.2 x).trans (space.2 x).symm)
    exact ⟨xr,t,xt,px⟩
  refine ⟨A,all,?_,law⟩
  intro p o
  let φ : UnarySchema 2 := ⟨closedₛ ghWoodinTupleStratum_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [w,n].get i,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (space.1.isOrdinal K))
    (Fin.cases (ob_ordinal_l Z p o) (fun i => i.elim0)))
  intro a
  have read : φ.denote ρ a ↔ GhWoodinTupleStratum Z w n a := by
    simp only [φ,schema_eval,ghWoodinTupleStratum_sat_l Z]
    rfl
  exact read.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun x => (h x).trans (all x).symm,
    fun eq => eq.symm ▸ all⟩

theorem gh_woodin_tuple_fibre {w R S n : M.Domain} (real : Baire_d J w R)
    (words : Fseq_space_d J w w S) (p : M.Domain) (nw : M.mem n w) :
    let N := hb_model_l Z p
    let I := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))
    ∃ (A : M.Domain) (B O z L C : N.Domain), GhWoodinTupleStratum Z w n A ∧
      GhWideFibre Z w S p A B.val O.val z.val L.val C.val ∧ Cba_d I B O z ∧
      (∀ q, N.mem q B → q≠z → ∃ s x, Fn0_d n R s ∧ Rs_pack_d J w s x ∧ M.mem x A ∧ GhWideAt Z w S L.val q.val x) ∧
      ∀ s, Fn0_d n R s → ∃ x, M.mem x A ∧ Rs_pack_d J w s x ∧
        Generic_d N B O z (fun q => N.mem q B ∧ GhWideAt Z w S L.val q.val x) := by
  let N := hb_model_l Z p
  obtain ⟨A,st,od,ar⟩ := gh_woodin_tuple_stratum Z real n
  obtain ⟨B,O,z,L,C,fib,ba,_,points⟩ := gh_wide_fibre_exists Z real.1 words (gh_wide_fseq_hod Z real.1 words p)
    (od p ((real.1.isOrdinal K).mem nw))
  refine ⟨A,B,O,z,L,C,st,fib,ba,?_,?_⟩
  · intro q qb nz
    have yes : ∃ x, M.mem x A ∧ GhWideAt Z w S L.val q.val x := by
      apply Classical.byContradiction
      intro no
      apply nz
      apply Subtype.ext
      exact gh_wide_label_ext Z fib.1 fib.2.1 qb ba.bot_mem (fun x xa =>
        iff_of_false (fun h => no ⟨x,xa,h⟩) (fib.2.2.2.2.1 x xa))
    obtain ⟨x,xa,hit⟩ := yes
    obtain ⟨s,ss,pack⟩ := ((ar x).mp xa).2
    exact ⟨s,x,ss,pack,xa,hit⟩
  · intro s fs
    obtain ⟨x,xr,pack,_⟩ := rs_pack_exists_l Z real nw (fn0_function_l K fs)
    have xa := (ar x).mpr ⟨xr,s,fs,pack⟩
    exact ⟨x,xa,pack,points x xa⟩

#print axioms gh_woodin_tuple_stratum
#print axioms gh_woodin_tuple_fibre
end UltimateL.Intro.RankMarker
