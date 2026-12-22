import UltimateL_Intro_WeakJoins

/-!
# Compressing an internal list into one UB parameter

The induction predicate is an internal separated subset of ω. No
identification of internally finite lists with external tuples is used.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {w R Γ A X τ f S x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {i j B T F : M.Domain}

set_predicate Append / append_m (T i B F) in M :=
  ⟪∀ q, q ∈ F ↔ q ∈ T ∨ kpair0_sat_l(q,i,B)⟫

set_predicate HasCode / hasCode_m (Γ i) in M using Z.1 :=
  ⟪∀ F, fn0_sat_l(i,Γ,F) → ∃ E ∈ Γ, ob_sat_l(E,F)⟫

include Z in
theorem ob_append (h : Append (M := M) T i B F) (oi : M.IsOrdinal i)
    (first : Ob_d (M := M) A T) (last : Ob_d (M := M) A B) : Ob_d (M := M) A F := by
  let φ : UnarySchema 3 := {code := closedₛ append_m (.bound 1) (.bound 2) (.bound 3) .newest}
  let ρ : Env M 3 := ⟨fun k => [T,i,B].get k,fun _ => A⟩
  have par : ∀ k, Ob_d (M := M) A (ρ.bound k) :=
    Fin.cases first (Fin.cases (ob_ordinal_l Z A oi) (Fin.cases last (fun k => k.elim0)))
  apply ob_closed_l Z A φ ρ par
  intro a
  simp only [schema_read,φ]
  apply (append_sat_l Z.1 (ρ.push a) (.bound 1) (.bound 2) (.bound 3) .newest).trans
  exact ⟨fun g => Z.1.eq_of_same_members a F fun y => (g y).trans (h y).symm,
    fun eq => eq.symm ▸ h⟩

include Z in
theorem split_last (ij : M.SuccessorOf j i) (ff : Fn0_d (M := M) j Γ F) :
    ∃ T' B', Fn0_d (M := M) i Γ T' ∧ M.mem B' Γ ∧ Append (M := M) T' i B' F := by
  have ij' := (ij i).mpr (.inr (fun _ => Iff.rfl))
  obtain ⟨b,hb,ib⟩ := ff.2.1 i ij'
  obtainₛ t,fn,read := ⟪k ∈ i ↦ a ∈ Γ | a ∈ Γ ∧ rd_entry0_sat_l(k,a,F)⟫ using I
  case total => exact fun k hk => ff.2.1 k ((ij k).mpr (.inl hk))
  case unique => exact fun k hk a a' h g => ff.2.2 k ((ij k).mpr (.inl hk)) a h.1 a' g.1 h.2 g.2
  refine ⟨t,b,fn0_of_function_l (ZF.modelsKP Z) fn,hb,?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨k,hk,a,ha,p⟩ := ff.1 q hq
    rcases (ij k).mp hk with ki | eq
    · obtain ⟨s,ps,st⟩ := (read k a).mpr ⟨ki,ha,q,p,hq⟩
      exact Or.inl ((I.unique ps p) ▸ st)
    · obtain rfl := Z.1.eq_of_same_members k i eq
      exact Or.inr ((ff.2.2 k hk a ha b hb ⟨q,p,hq⟩ ib) ▸ p)
  · rintro (h|k)
    · obtain ⟨n,_,a,_,pa⟩ := (fn0_of_function_l (ZF.modelsKP Z) fn).1 q h
      obtain ⟨s,ps,sf⟩ := ((read n a).mp ⟨q,pa,h⟩).2.2
      exact (I.unique ps pa) ▸ sf
    · obtain ⟨p,hp,pf⟩ := ib
      exact (I.unique hp k) ▸ pf

include Z in
theorem code_list (hw : M.IsOmega w) (base : ∃ t, M.mem t Γ)
    (join : Joins (M := M) Γ) : ∀ n, M.mem n w → HasCode (M := M) Γ n := by
  apply hw.induction (HasCode (M := M) Γ)
  · obtainₛ D,hD := ⟪n ∈ w | HasCode(Γ,n)⟫
    exact ⟨D,hD⟩
  · intro e he t fn
    obtain ⟨b,hb⟩ := base
    have empty (x') (h : M.mem x' t) : False := (fn.1 x' h).elim fun k g => he k g.1
    have ht : M.mem t w := by
      obtain ⟨z,hz,zw⟩ := hw.1.1
      exact (Z.1.eq_of_same_members z t fun k => iff_of_false (hz k) (empty k)) ▸ zw
    exact ⟨b,hb,ob_ordinal_l Z b (hw.members_areOrdinals (ZF.modelsKP Z) t ht)⟩
  · intro n hn ih m nm t fn
    obtain ⟨t',b,ft',hb,eq⟩ := split_last Z nm fn
    obtain ⟨a,ha,at'⟩ := ih t' ft'
    obtain ⟨c,hc,ca,cb⟩ := join a ha b hb
    exact ⟨c,hc,ob_append Z eq (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
      (ob_trans_l Z ca at') cb⟩

set_predicate OneCode / oneCode_m (Γ E q x) in M using I :=
  ⟪∃ p, kpair0_sat_l(p,Γ,E) ∧ ob_eval_sat_l(q,p,x)⟫

theorem code_unique {q y} (a : OneCode Z Γ A q x) (b : OneCode Z Γ A q y) : x = y := by
  obtain ⟨s,hs,sx⟩ := a
  obtain ⟨t,ht,ty⟩ := b
  obtain rfl := kpair_unique_l M Z.1 hs ht
  exact ob_eval_unique_l I Z sx ty

theorem one_parameter (base : ∃ t, M.mem t Γ) (join : Joins (M := M) Γ)
    (op : Op_d (M := M) Γ x) :
    ∃ E, M.mem E Γ ∧ ∃ q, M.IsOrdinal q ∧ OneCode Z Γ E q x := by
  obtain ⟨v,hv⟩ := ZF.exists_omega Z
  obtain ⟨n,b,p,hn,fn,pair,h⟩ := (op_statement_l Z hv).mp op
  obtain ⟨E,hE,eb⟩ := code_list Z hv base join n hn b (fn0_of_function_l (ZF.modelsKP Z) fn)
  obtain ⟨t,ht⟩ := I.total Γ E
  obtain ⟨g,e⟩ := ob_pair_components_l Z t (ob_parameter_l Z t) ht
  have tp := ob_pair_l Z t g (ob_trans_l Z e eb) pair
  obtain ⟨q,hq⟩ := (ob_code_l I Z).mp (ob_trans_l Z tp h)
  exact ⟨E,hE,q,hq.elim (fun _ u => od_eval_ordinal_l I Z u.1),t,ht,hq⟩

/-- Each element of N = L(Γ,ℝ) has *one* UB parameter and one ordinal
index for the same partial evaluation operation inside N. -/
theorem internal_single (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S) (a : (relativeModel Z S).Domain) :
    let N := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    ∃ E : N.Domain, N.mem E (gamma Z s) ∧
      ∃ q, N.IsOrdinal q ∧ OneCode W (gamma Z s) E q a := by
  let W := la_model_zf_l S Z s.transitive
  have j := la_inner_l Z s.transitive
  have join := joins_of_ambient Z W j (r := s.real Z) (b := gamma Z s) real good
  exact one_parameter W ⟨s.real Z,(parameters Z real good).all⟩ join (internal_op Z real good s a)

end UltimateL.Intro.WeakCollapse
