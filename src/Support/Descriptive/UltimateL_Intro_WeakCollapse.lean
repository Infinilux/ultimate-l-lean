import UltimateL_Intro_PointwiseFailure
import UltimateL_WellFoundedTrace

/-!
# Woodin 4.9(2): the exact forcing assertion used by Theorem 3.7

This identifies the weak-sealing component with a single sentence of
the pure membership language. The reduction itself is unconditional.
No assertion here that ZFC proves the sentence, and no appeal to the
other two inputs (Steel or pointwise capture).
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable {M : Structure.{u}}

section Read
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem trace_iff {w R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) :
    M.SatisfiesSentence traceSentence ↔ Trace (M := M) R Γ := by
  rw [satisfies_trace Z]
  refine ⟨?_,fun h => ⟨w,R,Γ,real,good,h⟩⟩
  rintro ⟨v,r,g,reals,all,h⟩
  obtain rfl := real.1.eq_l Z.1 reals.1
  obtain rfl := baire_unique_l I Z.1 real reals
  obtain rfl := Z.1.eq_of_same_members Γ g fun x => (good x).trans (all x).symm
  exact h

set_predicate Poset / poset_m (w δ K P U) in M using I, Z.1 :=
  ⟪Formula.satisfies_isCartesianProduct_iff(K,δ,w) ∧
    (∀ p, p ∈ P ↔ Fn_d(w,K,δ,p) ∧ LevyValues(w,δ,p)) ∧
    (∀ p q, entry_sat_l(p,q,U) ↔ p ∈ P ∧ q ∈ P ∧ q ⊆ p)⟫

set_predicate Forcing / forcing_m (P U) in M using Z.1 :=
  ⟪force_all_anchor_sat_l[⟨hasTrace_m,hasTrace_m_freeClosed⟩] (rowₛ[] , P, U, P)⟫

end Read

section Code
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

set_predicate Instance / instance_m () bound in M using Z.1,I,Z,C :=
  ⟪∀ w δ K P U, Formula.satisfies_isOmega_iff(w) → supercompact_sat_l(δ) →
    (∀ α, Formula.satisfies_isOrdinal_iff(α) → ∃ β, α ∈ β ∧ woodin_sat_l(β)) →
    Poset(w,δ,K,P,U) → Forcing(P,U)⟫

noncomputable def weakSentence : Sentence :=
  Sentence.ofFormula instance_m instance_m_freeClosed

theorem satisfies :
    M.SatisfiesSentence weakSentence ↔
      ∀ (w δ K P U : M.Domain), M.IsOmega w → SupercompactAt I δ →
        Wd_proper_d I → Levy Z w δ K P U → Forcing (M := M) P U := by
  obtain ⟨y⟩ := M.nonempty
  let f := fun _ : FreeVarId => y
  rw [← sat_at weakSentence f]
  rw [show Formula.satisfies (ℳ := M) ⟨Fin.elim0,f⟩ weakSentence.formula ↔ Instance C
    from instance_sat_l C ⟨Fin.elim0,f⟩]
  refine ⟨fun h w δ K P U omega sc pc l =>
    h w δ K P U omega sc pc ⟨l.positions,l.conditions,l.order⟩,?_⟩
  exact fun h w δ K P U omega sc pc l => h w δ K P U omega sc pc ⟨l.1,l.2.1,l.2.2⟩

end Code

/-- The exact last field of TraceTests at one ground. -/
def Test (c : Context.{u}) : Prop :=
  ∀ (h : Collapse c) (w R Γ : (Collapse.extension c h).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) w R →
      TopGamma (M := Collapse.extension c h) w R Γ → Trace R Γ

theorem test_iff (c : Context.{u}) :
    Test c ↔ ∀ h : Collapse c, (Collapse.extension c h).SatisfiesSentence traceSentence := by
  constructor
  · intro t h
    obtain ⟨w,R,Γ,real,good⟩ := topGround (Collapse.zf c h)
    exact (trace_iff (Collapse.zf c h) real good).mpr (t h w R Γ real good)
  · intro s h w R Γ real good
    exact (trace_iff (Collapse.zf c h) real good).mp (s h)

theorem test_of_sentence (c : Context.{u}) (sat : c.M.SatisfiesSentence weakSentence) :
    Test c := by
  rw [test_iff]
  intro h
  have f := (satisfies c.C).mp sat c.w c.δ h.K h.P h.U c.omega c.sc c.pc h.levy
  obtain ⟨p,hp⟩ := h.generic.inhabited
  obtain ⟨a⟩ := (Collapse.extension c h).nonempty
  refine (sat_at traceSentence (fun _ => a)).mp ?_
  exact (forcing_closed_truth_l (ZFC.models_zf_l c.C) (h.levy.poset _) h.generic
    hasTrace_m hasTrace_m_freeClosed ⟨Fin.elim0,fun _ => h.P⟩ ⟨Fin.elim0,fun _ => a⟩
    (fun i => i.elim0)).mp ⟨p,hp,f p (h.generic.proper p hp).1 (h.generic.proper p hp).2⟩

theorem sentence_of_countable (C : M.Models ZFC)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (h : ∀ (c : Context.{u}), c.M = M → Test c) :
    M.SatisfiesSentence weakSentence := by
  rw [satisfies C]
  intro w δ K P U omega sc pc levy p hp _
  let c : Context := ⟨M,C,count,w,δ,omega,sc,pc⟩
  apply (forces_env_l (ZFC.models_zf_l C).1 hasTrace_m hasTrace_m_freeClosed
    ⟨Fin.elim0,fun _ => p⟩ ⟨Fin.elim0,fun _ => P⟩ (fun _ => rfl) p).mp
  apply forces_countable C (Levy.poset _ levy) count _ hasTrace_m_freeClosed
    Fin.elim0 (fun i => i.elim0) hp
  intro G g _ ξ _
  have tr := (test_iff c).mp (h c rfl) ⟨K,P,U,levy,G,g⟩
  exact (Formula.closed_env_l hasTrace_m hasTrace_m_freeClosed
    (ρ := ⟨Fin.elim0,ξ.free⟩) (η := ξ) (funext fun i => i.elim0)).mp
      ((sat_at traceSentence ξ.free).mpr tr)

theorem sentence_of_tests (C : M.Models ZFC) (h : ∀ c : Context.{u}, Test c) :
    M.SatisfiesSentence weakSentence := by
  obtain ⟨a⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a⟩
  obtain ⟨N,_,th,_,_,cnt⟩ := FirstOrderSemantics.countable_env_l M C.1 ρ
  have cn := (th ZFC).mpr C
  have sn := sentence_of_countable cn cnt (fun c _ => h c)
  let T : YesMetaZFC.SetTheory.Theory := fun p => p = weakSentence
  have mt : N.Models T := ⟨cn.1,fun _ eq => Eq.mpr (congrArg N.SatisfiesSentence eq) sn⟩
  exact ((th T).mp mt).2 _ rfl

/-- Well-founded inputs give exactly the assertion for every
externally well-founded ground, with no bound on external cardinality. -/
theorem sentence_wf_iff :
    (∀ (c : Context.{u}), WellFounded c.M.mem → Test c) ↔
      ∀ (A : Structure.{u}), A.Models ZFC → WellFounded A.mem →
        A.SatisfiesSentence weakSentence := by
  refine ⟨?_,fun s c wf => test_of_sentence c (s c.M c.C wf)⟩
  intro h A C wf
  obtain ⟨a⟩ := A.nonempty
  let ρ : Env A 0 := ⟨Fin.elim0,fun _ => a⟩
  obtain ⟨N,CN,wfN,count,η,tr⟩ := wf_env C wf ρ
  have sn := sentence_of_countable CN count (fun c e => h c (e.symm ▸ wfN))
  have sn' := (sat_at weakSentence η.free).mpr sn
  apply (sat_at weakSentence ρ.free).mp
  apply (tr _ instance_m_freeClosed).mpr
  exact (Formula.closed_env_l instance_m instance_m_freeClosed
    (ρ := ⟨Fin.elim0,η.free⟩) (η := η) (funext fun i => i.elim0)).mp sn'

/-- For arbitrary countable models, the missing input is exactly one
ordinary ZFC derivation. This is stronger in scope than the WF tests. -/
theorem weak_iff_derives :
    (∀ c : Context.{0}, Test c) ↔ Derives ZFC weakSentence := by
  constructor
  · intro h
    exact FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
      (fun _ C => sentence_of_tests C h)
  · intro d c
    exact test_of_sentence c (FirstOrderSemantics.sound_l c.C d)

end UltimateL.Intro.WeakCollapse
