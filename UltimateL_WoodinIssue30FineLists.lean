import YesMetaZFC.Model.Boolean.Ultrafilter
/-!
# Issue 30: a fine ultrafilter on finite requirements

This is an external compactness device, not a stationary-tower
filter and not a new hypothesis on the object model.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.Model.Boolean

variable {ι : Type}

private def sets (X : Type) : BA_alg (X → Prop) where
  le a b := ∀ i, a i → b i
  bot _ := False
  le_refl _ _ h := h
  le_trans h k i hi := k i (h i hi)
  le_antisymm h k := funext fun i => propext ⟨h i,k i⟩
  bot_le _ _ h := h.elim
  meet a b i := a i ∧ b i
  imp a b i := a i → b i
  le_meet_iff _ _ _ := ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩
  le_imp_iff _ _ _ := ⟨fun h i hi => h i hi.1 hi.2,fun h i hi bi => h i ⟨hi,bi⟩⟩
  double_neg a := funext fun i => propext (Classical.not_not (a:=a i))

structure Ultra (ι : Type) where
  large : (ι → Prop) → Prop
  all : ∀ {P}, (∀ i, P i) → large P
  mono : ∀ {P Q}, large P → (∀ i, P i → Q i) → large Q
  meet : ∀ {P Q}, large P → large Q → large (fun i => P i ∧ Q i)
  proper : ¬ large (fun _ => False)
  dichotomy : ∀ P, large P ∨ large (fun i => ¬ P i)

theorem fine_lists (X : Type) : ∃ U : Ultra (List X), ∀ x, U.large (fun l => x ∈ l) := by
  let F : Filter_l (sets (List X)) := {
    mem P := ∃ s : List X, ∀ t, (∀ x, x ∈ s → x ∈ t) → P t
    top_mem := ⟨[],fun _ _ h => h⟩
    upward := by
      rintro _ _ ⟨s,h⟩ le
      exact ⟨s,fun t cover => le t (h t cover)⟩
    meet_mem := by
      rintro _ _ ⟨s,h⟩ ⟨t,k⟩
      exact ⟨s ++ t,fun l cover =>
        ⟨h l (fun x hx => cover x (List.mem_append.mpr (.inl hx))),
          k l (fun x hx => cover x (List.mem_append.mpr (.inr hx)))⟩⟩ }
  have ok : F.Proper_l := by
    rintro ⟨s,h⟩
    exact h s (fun _ a => a)
  obtain ⟨G,maxi,ext⟩ := F.tarski_extension_l ok
  have both := (Filter_l.maximal_iff_l G).mp maxi
  refine ⟨⟨G.mem,(fun h => G.upward G.top_mem (fun i _ => h i)),(fun h k => G.upward h k),
    (fun h k => G.meet_mem h k),both.1,both.2⟩,?_⟩
  intro x
  exact ext _ ⟨[x],fun _ cover => cover x (List.mem_cons_self ..)⟩

namespace Ultra
variable (U : Ultra ι)
theorem witness {P : ι → Prop} (h : U.large P) : ∃ i, P i := by
  apply Classical.byContradiction
  intro no
  exact U.proper (U.mono h (fun i hi => no ⟨i,hi⟩))

theorem neg (P : ι → Prop) : U.large (fun i => ¬ P i) ↔ ¬ U.large P := by
  exact ⟨fun n h => U.proper (U.mono (U.meet n h) (fun _ k => k.1 k.2)),
    fun no => (U.dichotomy P).resolve_left no⟩

theorem conj (P Q : ι → Prop) : U.large (fun i => P i ∧ Q i) ↔ U.large P ∧ U.large Q :=
  ⟨fun h => ⟨U.mono h (fun _ a => a.1),U.mono h (fun _ a => a.2)⟩,fun h => U.meet h.1 h.2⟩

theorem imp (P Q : ι → Prop) : U.large (fun i => P i → Q i) ↔ (U.large P → U.large Q) := by
  refine ⟨fun h p => U.mono (U.meet h p) (fun _ a => a.1 a.2),?_⟩
  intro f
  rcases U.dichotomy P with p | n
  · exact U.mono (f p) (fun _ q _ => q)
  · exact U.mono n (fun _ h p => (h p).elim)

theorem iff (P Q : ι → Prop) : U.large (fun i => P i ↔ Q i) ↔ (U.large P ↔ U.large Q) := by
  rw [show (fun i => P i ↔ Q i) = (fun i => (P i → Q i) ∧ (Q i → P i)) from
    funext fun _ => propext iff_iff_implies_and_implies,U.conj,U.imp,U.imp]
  exact iff_iff_implies_and_implies.symm

theorem disj (P Q : ι → Prop) : U.large (fun i => P i ∨ Q i) ↔ U.large P ∨ U.large Q := by
  constructor
  · intro h
    rcases U.dichotomy P with p | n
    · exact .inl p
    · exact .inr (U.mono (U.meet h n) (fun _ k => k.1.resolve_left k.2))
  · rintro (p | q)
    · exact U.mono p (fun _ h => .inl h)
    · exact U.mono q (fun _ h => .inr h)

theorem exists_iff {A : ι → Type} (ne : ∀ i, Nonempty (A i)) (P : ∀ i, A i → Prop) :
    U.large (fun i => ∃ t, P i t) ↔ ∃ f : ∀ i, A i, U.large (fun i => P i (f i)) := by
  constructor
  · intro hit
    have one i : ∃ t, (∃ x, P i x) → P i t := by
      by_cases h : ∃ x, P i x
      · obtain ⟨x,hx⟩ := h
        exact ⟨x,fun _ => hx⟩
      · exact ⟨Classical.choice (ne i),fun f => (h f).elim⟩
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice one
    exact ⟨f,U.mono hit hf⟩
  · rintro ⟨f,hf⟩
    exact U.mono hf (fun i h => ⟨f i,h⟩)

theorem forall_iff {A : ι → Type} (ne : ∀ i, Nonempty (A i)) (P : ∀ i, A i → Prop) :
    U.large (fun i => ∀ t, P i t) ↔ ∀ f : ∀ i, A i, U.large (fun i => P i (f i)) := by
  constructor
  · exact fun h f => U.mono h (fun i t => t (f i))
  · intro h
    apply Classical.byContradiction
    intro no
    have counter := U.mono ((U.neg _).mpr no) (fun _ a => Classical.not_forall.mp a)
    obtain ⟨f,bad⟩ := (U.exists_iff ne (fun i t => ¬ P i t)).mp counter
    exact (U.neg _).mp bad (h f)

end Ultra
#print axioms fine_lists
end UltimateL.Intro.WeakCollapse.FiniteShell
