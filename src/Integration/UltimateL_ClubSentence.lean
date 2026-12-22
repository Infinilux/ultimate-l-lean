import UltimateL_DenseClub
import UltimateL_LocalBaire

/-! # A pure membership sentence for the remaining topological step

The code quantifies over bounded collapse tables in the ground. Neither
tower generics nor external enumerations occur in the sentence. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open InnerModel.Relative

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

set_predicate AgreesOn / agreesOn_m (w W Q S K D R A b p f t) in M using I, Z.1 :=
  ⟪∀ L, L ⊆ W → Formula.satisfies_cardinalLessOrEqual_iff(L,w) →
    Fs_closed_d(w,f,L) → ∀ G r, Fragment(Q,S,L,G) → b ∈ G → p ∈ G → r ∈ R →
    GraphRead(K,D,G,r) → (r ∈ A ↔ p ∈ t)⟫

set_predicate ReadCode / readCode_m (w δ V R A) in M using I, Z.1, Z, C :=
  ⟪∀ α B P U, Poset(w,α,B,P,U) → α ∈ δ →
    ∀ K, Formula.satisfies_isCartesianProduct_iff(K,w,w) →
    ∀ D, (∀ q z, entry_sat_l(q,z,D) → q ∈ P) → ∀ b ∈ P,
    ∃ β J Q S p W Y f t, α ⊆ β ∧ β ∈ δ ∧ Poset(w,β,J,Q,S) ∧ p ∈ Q ∧ b ⊆ p ∧
      W ∈ V ∧ Q ⊆ W ∧ (∀ X, X ⊆ Q → X ∈ W) ∧ fseq_space_sat_l(w,W,Y) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,Y,W) ∧ AgreesOn(w,W,Q,S,K,D,R,A,b,p,f,t)⟫

set_predicate LocalTests / localTests_m (w V R A) in M :=
  ⟪∀ X ∈ V, ∀ T ∈ V, ∀ f ∈ V, Topology(X,T) → Continuous(w,R,X,T,f) →
    ∀ U ∈ T, (∃ x, x ∈ U) → ∃ B F, B ∈ T ∧ (∃ y, y ∈ B) ∧ B ⊆ U ∧ B ⊆ X ∧
      UniformPiece(w,R,A,T,f,B,F)⟫

set_predicate LocalInstance / localInstance_m () bound in M using Z.1,I,Z,C,(ZF.modelsKP Z) :=
  ⟪∀ w δ V R Γ p S A, Formula.satisfies_isOmega_iff(w) → supercompact_sat_l(δ) →
    (∀ α, Formula.satisfies_isOrdinal_iff(α) → ∃ β, α ∈ β ∧ woodin_sat_l(β)) →
    v_sat_l(δ,V) → baire_sat_l(w,R) → topGamma_sat_l(w,R,Γ) →
    pair_sat_l(p,Γ,R) → tc_sat_l(p,S) → A ⊆ R → la_sat_l(S,A) →
    ReadCode(w,δ,V,R,A) → LocalTests(w,V,R,A)⟫

noncomputable def localSentence : Sentence :=
  Sentence.ofFormula localInstance_m localInstance_m_freeClosed

theorem local_read : M.SatisfiesSentence localSentence ↔ LocalInstance C := by
  obtain ⟨x⟩ := M.nonempty
  exact (sat_at localSentence (fun _ => x)).symm.trans
    (localInstance_sat_l C ⟨Fin.elim0,fun _ => x⟩)

variable (c : Context.{u}) (w : Window c)
local_alias "Z₀" => ZFC.models_zf_l c.C

theorem read_code {R A : c.M.Domain} (read : ClubRead c w R A) :
    ReadCode c.C c.w c.δ w.V R A := by
  intro α B P U pos ad K prod D bounds b hb
  obtain ⟨β,J,Q,S,p,W,Y,f,d,ab,bd,l,hp,bp,sw,sub,pow,words,fn,ok⟩ :=
    read α B P U ⟨pos.1,pos.2.1,pos.2.2⟩ ad K prod D bounds b hb
  have bit : ∃ t, ∀ r, polarity d (c.M.mem r A) → (c.M.mem r A ↔ c.M.mem p t) := by
    cases d
    · exact ⟨p,fun _ h => ⟨fun yes => (h yes).elim,
        fun no => (KP.mem_irrefl_d (ZF.modelsKP Z₀) p no).elim⟩⟩
    · exact ⟨Q,fun _ h => ⟨fun _ => hp,fun _ => h⟩⟩
  obtain ⟨t,ht⟩ := bit
  exact ⟨β,J,Q,S,p,W,Y,f,t,ab,bd,⟨l.positions,l.conditions,l.order⟩,hp,bp,sw,sub,pow,
    words,fn,fun L lw cnt cl G r frag bg pg rr ev => ht r (ok L lw cnt cl G r frag bg pg rr ev)⟩


theorem code_read {R A : c.M.Domain} (read : ReadCode c.C c.w c.δ w.V R A) :
    ClubRead c w R A := by
  intro α B P U pos ad K prod D bounds b hb
  obtain ⟨β,J,Q,S,p,W,Y,f,t,ab,bd,l,hp,bp,sw,sub,pow,words,fn,ok⟩ :=
    read α B P U ⟨pos.positions,pos.conditions,pos.order⟩ ad K prod D bounds b hb
  have bit : ∃ d, ∀ r, (c.M.mem r A ↔ c.M.mem p t) → polarity d (c.M.mem r A) := by
    rcases Classical.em (c.M.mem p t) with h | h
    · exact ⟨true,fun _ eq => eq.mpr h⟩
    · exact ⟨false,fun _ eq hr => h (eq.mp hr)⟩
  obtain ⟨d,hd⟩ := bit
  exact ⟨β,J,Q,S,p,W,Y,f,d,ab,bd,⟨l.1,l.2.1,l.2.2⟩,hp,bp,sw,sub,pow,
    words,fn,fun L lw cnt cl G r frag bg pg rr ev => hd r (ok L lw cnt cl G r frag bg pg rr ev)⟩

include C in
theorem local_iff_rank {ω R A V : M.Domain} (hw : M.IsOmega ω) :
    LocalTests (M := M) ω V R A ↔ RankUB (M := M) ω R A V := by
  constructor
  · intro h X hx T ht f hf top cont
    exact local_certificate C hw top (h X hx T ht f hf top cont)
  · intro h X hx T ht f hf top cont U hu ne
    obtain ⟨F,dense,O,ho,law⟩ := h X hx T ht f hf top cont
    by_cases meets : ∃ x, M.mem x U ∧ M.mem x O
    · obtain ⟨x,xu,xo⟩ := meets
      obtain ⟨B,hb,both⟩ := top.1.2.2 U hu O ho
      have sub := top.1.2.1 B hb
      refine ⟨B,F,hb,⟨x,(both x (top.1.2.1 U hu x xu)).mpr ⟨xu,xo⟩⟩,
        fun y hy => ((both y (sub y hy)).mp hy).1,sub,dense,.inl ?_⟩
      exact fun y hy res => (law y (sub y hy) res).mp ((both y (sub y hy)).mp hy).2
    · exact ⟨U,F,hu,ne,fun _ h => h,top.1.2.1 U hu,dense,.inr
        fun y hy res yes => meets ⟨y,hy,(law y (top.1.2.1 U hu y hy) res).mpr yes⟩⟩

theorem instance_of_weak (sat : M.SatisfiesSentence weakSentence)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) : LocalInstance C := by
  intro ω δ V R Γ p S A hw sc pc _rank real good pair tc sub la _
  have trace := (trace_iff Z real good).mp
    (((ground_read C).mp ((ground_equivalence C count).mp sat)) ⟨δ,sc⟩ pc)
  have s : Seed (M := M) Γ R S := ⟨p,pair,tc⟩
  have ub := (all_iff Z real good s _).mp ((trace_iff_queries Z real good s).mp trace) A sub la
  exact (local_iff_rank C hw).mpr (fun X _ T _ f _ => ub X T f)

theorem trace_of_local (locality : LocalInstance c.C) :
    c.M.SatisfiesSentence traceSentence := by
  obtain ⟨w'⟩ := window_exists c c.woodin
  obtain ⟨R,real⟩ := baire_exists_l (pairs c.C) Z₀ c.omega
  obtain ⟨Γ,good⟩ := topGamma_exists Z₀ c.w R
  obtain ⟨S,s⟩ := seed_exists Z₀ Γ R
  apply (trace_iff Z₀ real good).mpr
  apply (trace_iff_small c real good s w'.rank).mpr
  intro b hb a sel
  have read := selected_club_read c w' real good s b hb a sel
  obtain ⟨p,pair,tc⟩ := id s
  exact (local_iff_rank c.C c.omega).mp (locality c.w c.δ w'.V R Γ p S a.val c.omega c.sc
    c.pc w'.rank real good pair tc (selected_subset Z₀ s sel) a.property (read_code c w' read))

include C in
theorem local_equivalence (cnt : ∃ e : Nat → M.Domain, Function.Surjective e) :
    M.SatisfiesSentence weakSentence ↔ M.SatisfiesSentence localSentence := by
  rw [local_read C]
  refine ⟨fun sat => instance_of_weak C sat cnt,?_⟩
  intro h
  apply (ground_equivalence C cnt).mpr
  apply (ground_read C).mpr
  rintro ⟨δ,sc⟩ pc
  obtain ⟨ω,hw⟩ := ZF.exists_omega Z
  exact trace_of_local ⟨M,C,cnt,ω,δ,hw,sc,pc⟩ h


private theorem zfc_of_countable (φ : Sentence)
    (h : ∀ (N : Structure.{0}), N.Models ZFC →
      (∃ e : Nat → N.Domain, Function.Surjective e) → N.SatisfiesSentence φ) :
    Derives ZFC φ := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro M C
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  obtain ⟨N,_,th,_,_,cnt⟩ := FirstOrderSemantics.countable_env_l M C.1 ρ
  have cn := (th ZFC).mpr C
  let T : YesMetaZFC.SetTheory.Theory := fun s => s = φ
  exact ((th T).mp ⟨cn.1,fun s eq => Eq.mpr (congrArg N.SatisfiesSentence eq)
    (h N cn cnt)⟩).2 _ rfl

noncomputable def localComparison : Sentence :=
  Sentence.ofFormula (.conj (.imp weakSentence.formula localSentence.formula)
    (.imp localSentence.formula weakSentence.formula))
    ⟨⟨weakSentence.freeClosed,localSentence.freeClosed⟩,
      localSentence.freeClosed,weakSentence.freeClosed⟩

/-- A derivation of the biconditional only. -/
theorem local_comparison_derivation : Derives ZFC localComparison := by
  apply zfc_of_countable
  intro N cn cnt
  obtain ⟨y⟩ := N.nonempty
  let f := fun _ : FreeVarId => y
  have eq := local_equivalence cn cnt
  rw [← sat_at weakSentence f,← sat_at localSentence f] at eq
  rw [← sat_at localComparison f]
  exact (Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_imp_iff _ _ _).mpr eq.mp,(Formula.satisfies_imp_iff _ _ _).mpr eq.mpr⟩

theorem derives_iff_local :
    Derives ZFC weakSentence ↔ Derives ZFC localSentence :=
  ⟨fun h => zfc_of_countable _ fun _ cn cnt =>
    (local_equivalence cn cnt).mp (FirstOrderSemantics.sound_l cn h),
   fun h => zfc_of_countable _ fun _ cn cnt =>
    (local_equivalence cn cnt).mpr (FirstOrderSemantics.sound_l cn h)⟩

end UltimateL.Intro.WeakCollapse
