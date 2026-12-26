import YesMetaZFC.Model.SetTheory.EM.BlueprintLongQuotient

/-! Coherence of all ordinal stretches of the *same* measured marked diagram.
Changing only the ordinal labels by an order embedding preserves and reflects
each exact original blueprint task; in particular it yields a coherent
direct system on the ranked equality quotients. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal

noncomputable def moveTerm {A O O' L : Type} (f : O → O')
    (s : Wt_term_m (A ⊕ O) L) : Wt_term_m (A ⊕ O') L :=
  s.subst (fun a => .gen (Sum.map id f a))

theorem sharp_move_support {A O O' L : Type} (f : O → O') (s : Wt_term_m (A ⊕ O) L) :
    (moveTerm f s).ord_support=s.ord_support.map f := by
  induction s with
  | gen a => cases a <;> rfl
  | app l n h ih =>
    simp only [moveTerm,Wt_term_m.subst,Wt_term_m.ord_support,List.map_flatten,List.map_ofFn]
    exact congrArg List.flatten (congrArg List.ofFn (funext ih))

private theorem moveBase {A O O' L : Type} (f : O → O') (s : Wt_term_m (A ⊕ O) L) :
    (moveTerm f s).base_support=s.base_support := by
  induction s with
  | gen a => cases a <;> rfl
  | app l n h ih => exact congrArg List.flatten (congrArg List.ofFn (funext ih))

private def moveCast {r : Nat} {L : Type} {n n' : Nat} (h : n=n') (s : Wt_term_m (Fin (n+r)) L) : Wt_term_m (Fin (n'+r)) L := h ▸ s

private theorem moveSlots {A O O' L : Type} (f : O → O') (b : List O) (r : List A)
    (s : Wt_term_m (Fin (b.length+r.length)) L) :
    wt_parameters_expand_l (b.map f) r (moveCast (List.length_map f).symm s) =
      moveTerm f (wt_parameters_expand_l b r s) := by
  have aux {n n' : Nat} (eqn : n=n') (g : Fin (n+r.length) → A ⊕ O) (g' : Fin (n'+r.length) → A ⊕ O')
      (agree : ∀ i, g' (i.cast (congrArg (· + r.length) eqn))=Sum.map id f (g i))
      (q : Wt_term_m (Fin (n+r.length)) L) :
      (moveCast eqn q).subst (fun i => .gen (g' i)) =
        moveTerm f (q.subst (fun i => .gen (g i))) := by
    subst n'
    induction q with
    | gen i => exact congrArg Wt_term_m.gen (agree i)
    | app l n t ih => exact congrArg (Wt_term_m.app l n) (funext ih)
  let u : b.length=(b.map f).length := (List.length_map f).symm
  let h := congrArg (· + r.length) u
  refine aux u (wt_parameter_gen_l b r) (wt_parameter_gen_l (b.map f) r) ?_ s
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have e : (Fin.castAdd r.length j).cast h=Fin.castAdd r.length (j.cast u) := Fin.ext rfl
    rw [e]
    simp only [wt_parameter_gen_l,Fin.addCases_left,Sum.map_inr]
    simp
  · have e : (Fin.natAdd b.length j).cast h=Fin.natAdd (b.map f).length j := by
      apply Fin.ext
      simp
    rw [e]
    simp only [wt_parameter_gen_l,Fin.addCases_right,Sum.map_inl,id_eq]

variable {M : Structure.{0}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option maxHeartbeats 5000000 in
theorem sharp_atom_forward {w B α β T} {P : M.Domain → Prop} (m : Bool)
    (s t : Bp_term_m I w B α T) (f : {x // M.mem x α} → {x // M.mem x β})
    (inc : ∀ a b, (a∈s.ord_support ∨ a∈t.ord_support) →
      (b∈s.ord_support ∨ b∈t.ord_support) → M.mem a.val b.val → M.mem (f a).val (f b).val) :
    Bp_atom_on_d I w B α T P m s t →
    Bp_atom_on_d I w B β T P m (moveTerm f s) (moveTerm f t) := by
  rintro ⟨b,r,s₀,t₀,pair,cover,base,es,et,payload⟩
  refine ⟨b.map f,r,moveCast (List.length_map f).symm s₀,
    moveCast (List.length_map f).symm t₀, List.pairwise_map.mpr ?_,?_,?_,?_,?_,?_⟩
  · exact pair.imp_of_mem (fun ha hb lt => inc _ _ ((cover _).mp ha) ((cover _).mp hb) lt)
  · intro x
    rw [sharp_move_support,sharp_move_support]
    simp only [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ((cover a).mp ha).elim (fun h => .inl ⟨a,h,rfl⟩) (fun h => .inr ⟨a,h,rfl⟩)
    · rintro (⟨a,h,rfl⟩|⟨a,h,rfl⟩)
      · exact ⟨a,(cover a).mpr (.inl h),rfl⟩
      · exact ⟨a,(cover a).mpr (.inr h),rfl⟩
  · simpa only [moveBase] using base
  · exact (moveSlots f b r s₀).trans (congrArg (moveTerm f) es)
  · exact (moveSlots f b r t₀).trans (congrArg (moveTerm f) et)
  · let Good (n : Nat) (q q' : Wt_term_m (Fin (n+r.length)) (St_label_m I w T)) : Prop :=
      ∃ N p a l F k, ∃ v : Fin (n+r.length+1) → M.Domain, ∃ j,
        Num_d n N ∧ Wt_seq_d I (fun i => (r.get i).val) p ∧ Sformula_d I w a l F k ∧
        (∀ i, Num_d i.val (v i)) ∧ Scompile_d I w l F k v (bp_template_m I m q q') ∧
        Mc_task_d I j a N p ∧ P j
    have keep {n : Nat} (e : b.length=n) : Good n (moveCast e s₀) (moveCast e t₀) := by
      subst n
      exact payload
    exact keep (List.length_map f).symm

theorem sharp_term_move_comp {A O O' O'' L : Type} (f : O→O') (g : O'→O'')
    (t : Wt_term_m (A ⊕ O) L) : moveTerm g (moveTerm f t)=moveTerm (g ∘ f) t := by
  induction t with
  | gen a => cases a <;> rfl
  | app l n h ih => exact congrArg (Wt_term_m.app l n) (funext ih)

theorem sharp_term_move_agree {A O O' L : Type} (f g : O→O') (t : Wt_term_m (A ⊕ O) L)
    (same : ∀ i, i ∈ t.ord_support → f i=g i) : moveTerm f t=moveTerm g t := by
  induction t with
  | gen a =>
    cases a with
    | inl _ => rfl
    | inr i => exact congrArg (fun x => Wt_term_m.gen (Sum.inr x)) (same i (by simp [Wt_term_m.ord_support]))
  | app l n h ih =>
    refine congrArg (Wt_term_m.app l n) (funext (fun j => ih j (fun i hi => same i ?_)))
    simp only [Wt_term_m.ord_support,List.mem_flatten,List.mem_ofFn]
    exact ⟨_,⟨j,rfl⟩,hi⟩

theorem sharp_term_move_id {A O L : Type}
    (t : Wt_term_m (A ⊕ O) L) : moveTerm id t=t := by
  induction t with
  | gen a => cases a <;> rfl
  | app l n h ih => exact congrArg (Wt_term_m.app l n) (funext ih)

/- The exact original normalized atomic task is preserved *and reflected*
on all ordinal lengths under an arbitrary order embedding, not just inclusions
into the original measured enumeration. Nonempty starting indices suffice for
the cofinal class system; only the reverse map off the image uses a default. -/
set_option maxHeartbeats 4000000 in
theorem sharp_atom_reindex {w B α β T} {P : M.Domain → Prop} (m : Bool)
    (s t : Bp_term_m I w B α T) (f : {x // M.mem x α} → {x // M.mem x β})
    (nonempty : Nonempty {x // M.mem x α}) (inj : Function.Injective f)
    (ord : ∀ a b, M.mem (f a).val (f b).val ↔ M.mem a.val b.val) :
    Bp_atom_on_d I w B β T P m (moveTerm f s) (moveTerm f t) ↔ Bp_atom_on_d I w B α T P m s t := by
  classical
  let g (b : {x // M.mem x β}) : {x // M.mem x α} :=
    if a : ∃ x, f x=b then Classical.choose a else Classical.choice nonempty
  have lg (a) : g (f a)=a := by
    have ex : ∃ x, f x=f a := ⟨a,rfl⟩
    exact inj (by simpa only [g,dite_eq_left ex] using Classical.choose_spec ex)
  have gf : g ∘ f = id := funext lg
  refine ⟨fun a => ?_,sharp_atom_forward I m s t f (fun a b _ _ => (ord a b).mpr)⟩
  have range (b) (h : b ∈ (moveTerm f s).ord_support ∨ b ∈ (moveTerm f t).ord_support) : ∃ x, f x=b := by
    rw [sharp_move_support,sharp_move_support] at h
    rcases h with h|h <;> obtain ⟨x,_,rfl⟩ := List.mem_map.mp h <;> exact ⟨x,rfl⟩
  have desc := sharp_atom_forward I m (moveTerm f s) (moveTerm f t) g (by
    intro a b ha hb ab
    obtain ⟨a,rfl⟩ := range a ha
    obtain ⟨b,rfl⟩ := range b hb
    simpa only [lg] using (ord a b).mp ab) a
  simpa only [sharp_term_move_comp,gf,sharp_term_move_id] using desc

/- The map induced on independently normalized quotients is injective and
preserves/reflects their actual membership relations. -/
set_option maxHeartbeats 4000000 in
theorem sharp_stretch_morphism {w B α β T} {P : M.Domain → Prop}
    (f : {x // M.mem x α} → {x // M.mem x β})
    (ne : Nonempty {x // M.mem x α}) (inj : Function.Injective f)
    (ord : ∀ a b, M.mem (f a).val (f b).val ↔ M.mem a.val b.val)
    (R : Setoid (Bp_term_m I w B α T)) (S : Setoid (Bp_term_m I w B β T))
    (er : ∀ a b, R.r a b ↔ Bp_atom_on_d I w B α T P false a b)
    (es : ∀ a b, S.r a b ↔ Bp_atom_on_d I w B β T P false a b)
    (r : Quotient R → Quotient R → Prop) (s : Quotient S → Quotient S → Prop)
    (mr : ∀ a b, r (Quotient.mk R a) (Quotient.mk R b) ↔ Bp_atom_on_d I w B α T P true a b)
    (ms : ∀ a b, s (Quotient.mk S a) (Quotient.mk S b) ↔ Bp_atom_on_d I w B β T P true a b) :
    ∃ h : Quotient R → Quotient S, (∀ a, h (Quotient.mk R a)=Quotient.mk S (moveTerm f a)) ∧
      Function.Injective h ∧ (∀ a b, s (h a) (h b) ↔ r a b) := by
  let h : Quotient R → Quotient S := Quotient.lift (fun a => Quotient.mk S (moveTerm f a))
    (fun a b ab => Quotient.sound ((es _ _).mpr ((sharp_atom_reindex I false a b f ne inj ord).mpr ((er _ _).mp ab))))
  refine ⟨h,fun _ => rfl,?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a => induction b using Quotient.inductionOn with
      | _ b => exact fun eq => Quotient.sound ((er a b).mpr
          ((sharp_atom_reindex I false a b f ne inj ord).mp ((es _ _).mp (Quotient.exact eq))))
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a => induction b using Quotient.inductionOn with
      | _ b => exact (ms (moveTerm f a) (moveTerm f b)).trans ((sharp_atom_reindex I true a b f ne inj ord).trans (mr a b).symm)

#print axioms sharp_stretch_morphism
end UltimateL.Intro.RankMarker.SteelCaseTwo
