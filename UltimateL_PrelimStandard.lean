import UltimateL_PrelimDirected

/-! # Recovering internal elementarity in ω-standard ambient models

The reverse of `InternalElem.external` requires decoding *all* of M's
finite programs. The hypothesis on ω is explicit and only needed for
the recursive program traversal, not for closure under directed unions.
No assumption on the external well-foundedness of the rest of M is made.
-/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (zf : M.Models ZF) {ω δ A W X C R D : M.Domain}

variable {m : Nat} {r : M.Domain → M.Domain → Prop} {p : M.Domain}

/-- The (one-place) predicate W precisely codes the (two-place) relation r
on A. No external information about r away from A is required. -/
def RelationCoding (M : Structure.{u}) (A W : M.Domain)
    (r : M.Domain → M.Domain → Prop) : Prop :=
  ∀ p, M.mem p A → (M.mem p W ↔
    ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ KPair_d M p x y ∧ r x y)

theorem coding_of_relation (kp : M.Models KP)
    (rel : M.IsSetRelationOn (kp_pair_l kp) W A) :
    RelationCoding M A W (fun x y => Rd_entry_d x y W) := by
  intro p _
  constructor
  · intro hp
    obtain ⟨x, y, xy⟩ := rel.1 p hp
    obtain ⟨hx, hy⟩ := rel.2 x y ⟨p, xy, hp⟩
    exact ⟨x, hx, y, hy, xy, p, xy, hp⟩
  · rintro ⟨x, _, y, _, xy, q, qxy, hq⟩
    exact (kp_pair_l kp).unique (left := x) (right := y) qxy xy ▸ hq

def Form.disj (φ ψ : Form m) : Form m := .neg (.conj (.neg φ) (.neg ψ))

theorem sat_disj (φ ψ : Form m) (v : Fin m → M.Domain) :
    Sat M r A (φ.disj ψ) v ↔ Sat M r A φ v ∨ Sat M r A ψ v := by
  simp only [Form.disj, Sat]
  exact ⟨fun h => (Classical.em _).elim Or.inl
    (fun neg => Or.inr (Classical.byContradiction fun neg' => h ⟨neg, neg'⟩)),
    fun h neg => h.elim neg.1 neg.2⟩

def Form.pair (i j k : Fin m) : Form m :=
  .conj (.mem j i) (.conj (.mem k i) (.neg (.ex (.conj (.mem 0 i.succ)
    (.neg (.disj (.eq 0 j.succ) (.eq 0 k.succ)))))))

theorem sat_pair (tr : M.TransitiveSet A) (v : Fin m → M.Domain)
    (i j k : Fin m) (hi : M.mem (v i) A) :
    Sat M r A (.pair i j k) v ↔ Pair_d M (v i) (v j) (v k) := by
  simp only [Form.pair, Sat, sat_disj, push_zero, push_succ]
  constructor
  · rintro ⟨hj, hk, h⟩ x
    exact ⟨fun hx => Classical.byContradiction fun no => h ⟨x, tr _ hi _ hx, hx, no⟩,
      fun eq => eq.elim (fun e => e.symm ▸ hj) (fun e => e.symm ▸ hk)⟩
  · intro h
    exact ⟨(h _).mpr (.inl rfl), (h _).mpr (.inr rfl),
      fun ⟨x, _, hx, no⟩ => no ((h x).mp hx)⟩

def Form.ordered (i j k : Fin m) : Form m :=
  .ex (.ex (.conj (.pair 0 j.succ.succ j.succ.succ)
    (.conj (.pair 1 j.succ.succ k.succ.succ) (.pair i.succ.succ 0 1))))

theorem sat_ordered (tr : M.TransitiveSet A) (v : Fin m → M.Domain)
    (i j k : Fin m) (hi : M.mem (v i) A) :
    Sat M r A (.ordered i j k) v ↔ KPair_d M (v i) (v j) (v k) := by
  have decode (t s : M.Domain) (ht : M.mem t A) (hs : M.mem s A) :
      Sat M r A (.conj (.pair 0 j.succ.succ j.succ.succ)
        (.conj (.pair 1 j.succ.succ k.succ.succ) (.pair i.succ.succ 0 1)))
        (push s (push t v)) ↔ M.IsSingletonOf s (v j) ∧ Pair_d M t (v j) (v k) ∧
          Pair_d M (v i) s t := by
    have h1 : push s (push t v) 1 = t := push_succ s (push t v) 0
    rw [Sat, sat_pair tr _ _ _ _ hs, Sat, sat_pair tr _ _ _ _ (by rw [h1]; exact ht),
      sat_pair tr _ _ _ _ (by rw [push_succ, push_succ]; exact hi)]
    simp only [h1, push_zero, push_succ, Pair_d, Structure.IsSingletonOf, or_self]
  rw [Form.ordered, Sat]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [Sat] at h
    obtain ⟨s, hs, hd⟩ := h
    exact ⟨s, t, (decode t s ht hs).mp hd⟩
  · rintro ⟨s, t, h, h', h''⟩
    have ht := tr _ hi _ ((h'' _).mpr (.inr rfl))
    have hs := tr _ hi _ ((h'' _).mpr (.inl rfl))
    refine ⟨t, ht, ?_⟩
    rw [Sat]
    exact ⟨s, hs, (decode t s ht hs).mpr ⟨h, h', h''⟩⟩

def Form.inGraph (i : Fin m) : Form m := .ex (.ex
  (.conj (.ordered i.succ.succ 1 0) (.rel 1 0)))

theorem sat_inGraph (tr : M.TransitiveSet A) (code : RelationCoding M A W r)
    (v : Fin m → M.Domain) (i : Fin m) (hi : M.mem (v i) A) :
    Sat M r A (.inGraph i) v ↔ M.mem (v i) W := by
  rw [code (v i) hi, Form.inGraph, Sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  rw [Sat]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  have eq : push y (push x v) 1 = x := push_succ y (push x v) 0
  rw [Sat, sat_ordered tr _ _ _ _ (by rw [push_succ, push_succ]; exact hi)]
  simp only [Sat, eq, push_zero, push_succ]

def Form.graph (i j : Fin m) : Form m :=
  .disj (.mem i j) (.conj (.eq i j) (.inGraph i))

variable {c n E F H : M.Domain}
theorem sat_graph (tr : M.TransitiveSet A) (code : RelationCoding M A W r)
    (pred : Spred_d I c A W R) (v : Fin m → M.Domain)
    (i j : Fin m) (hi : M.mem (v i) A) (hj : M.mem (v j) A) :
    Sat M r A (.graph i j) v ↔ M.PairMember I (v i) (v j) R := by
  rw [pred.2.2, Form.graph, sat_disj, Sat, Sat, Sat, sat_inGraph tr code v i hi]
  exact ⟨fun h => ⟨hi, hj, h⟩, fun h => h.2.2⟩

/-- Push a bound variable without changing the interpretation of any
other free variable, even when slots were shared. -/
noncomputable def rebind (i : M.Domain) (slots : M.Domain → Fin m) :
    M.Domain → Fin (m+1) := by
  classical
  exact fun j => if j = i then 0 else (slots j).succ

theorem rebind_agree {i x f g : M.Domain} {vars : List M.Domain}
    {slots : M.Domain → Fin m} {v : Fin m → M.Domain}
    (upd : Senv_update_d I f i x g)
    (bound : ∀ j, j ∈ vars → M.PairMember I j (v (slots j)) f) :
    ∀ j, j ∈ vars → M.PairMember I j ((push x v) (rebind (M := M) i slots j)) g := by
  classical
  intro j hj
  apply (upd.2 _ _).mpr
  by_cases eq : j = i
  · exact .inl ⟨eq, by simp [rebind, eq]⟩
  · exact .inr ⟨eq, by simp only [rebind, ite_eq_right eq, push_succ]; exact bound j hj⟩

def Reified (ω A R E F n l : M.Domain) (r : M.Domain → M.Domain → Prop) : Prop :=
  ∃ vars : List M.Domain, (∀ i, i ∈ vars → M.mem i ω) ∧
    ∀ m (slots : M.Domain → Fin m), ∃ φ : Form m,
      ∀ f, M.mem f E → ∀ v : Fin m → M.Domain,
        (∀ i, i ∈ vars → M.PairMember I i (v (slots i)) f) →
        (Ssat_d I A R E F n l f ↔ Sat M r A φ v)

include zf in
/-- Reify a program rooted at an externally accessible instruction.
The support may contain duplicates, which need not get distinct slots. -/
theorem reify_step (tr : M.TransitiveSet A) (code : RelationCoding M A W r)
    (pred : Spred_d I c A W R) (prog : Sfm_d I ω n F)
    (space : M.IsFunctionSpace I E ω A) (table : Seval_d I A R E F n H)
    {l : M.Domain} (acc : Acc M.mem l) (hl : M.mem l n) :
    Reified I ω A R E F n l r := by
  induction acc with
  | intro l _ ih =>
    obtain ⟨b, lb⟩ := (prog.2.1.2.2 l).mp hl
    rcases prog.2.2 l b lb with
        ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩
    · refine ⟨[i, j], ?_, fun m slots => ⟨.graph (slots i) (slots j), ?_⟩⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hi
        · exact hj
      · intro f hf v av
        have fi := av i (by simp)
        have fj := av j (by simp)
        have fn := (space f).mp hf
        exact (ssat_rel_l I zf prog table lb op space hf fi fj).trans
          (sat_graph I tr code pred v _ _ (fn.output_mem_of_pairMember fi)
            (fn.output_mem_of_pairMember fj)).symm
    · refine ⟨[i, j], ?_, fun m slots => ⟨.eq (slots i) (slots j), ?_⟩⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hi
        · exact hj
      · intro f hf v av
        rw [Sat]
        exact ssat_eq_l I zf prog table lb op space hf (av i (by simp)) (av j (by simp))
    · obtain ⟨u, hu, a⟩ := ih i hi (prog.2.1.1.transitive l hl i hi)
      obtain ⟨v, hv, b⟩ := ih j hj (prog.2.1.1.transitive l hl j hj)
      refine ⟨u ++ v, fun k hk => (List.mem_append.mp hk).elim (hu k) (hv k), ?_⟩
      intro m slots
      obtain ⟨φ, hφ⟩ := a m slots
      obtain ⟨ψ, hψ⟩ := b m slots
      refine ⟨.neg (.disj φ ψ), fun f hf t at' => ?_⟩
      rw [ssat_nor_l I zf prog table lb op hf, Sat, sat_disj,
        hφ f hf t (fun k hk => at' k (List.mem_append.mpr (.inl hk))),
        hψ f hf t (fun k hk => at' k (List.mem_append.mpr (.inr hk)))]
    · obtain ⟨u, hu, a⟩ := ih j hj (prog.2.1.1.transitive l hl j hj)
      refine ⟨u, hu, fun m slots => ?_⟩
      obtain ⟨φ, hφ⟩ := a (m+1) (rebind (M := M) i slots)
      refine ⟨.ex φ, fun f hf v av => ?_⟩
      rw [ssat_exists_l I zf prog table lb op hf, Sat]
      have fn := (space f).mp hf
      constructor
      · rintro ⟨x, g, hx, upd, ht⟩
        have hg := (space g).mpr (upd.function_l I fn hi hx)
        exact ⟨x, hx, (hφ g hg _ (rebind_agree I upd av)).mp ht⟩
      · rintro ⟨x, hx, ht⟩
        obtain ⟨g, upd, hg⟩ := senv_update_exists_l I zf fn hi hx
        exact ⟨x, g, hx, upd, (hφ g ((space g).mpr hg) _ (rebind_agree I upd av)).mpr ht⟩

/-- Project a coded assignment to a finite standard tuple of its values. -/
theorem name_slots {f : M.Domain} (fn : M.IsSetFunctionFromTo I f ω X)
    (ne : ∃ x, M.mem x X) (vars : List M.Domain) (hv : ∀ i, i ∈ vars → M.mem i ω) :
    ∃ (m : Nat) (slots : M.Domain → Fin m) (v : Fin m → M.Domain),
      (∀ j, M.mem (v j) X) ∧ ∀ i, i ∈ vars → M.PairMember I i (v (slots i)) f := by
  classical
  induction vars with
  | nil =>
    obtain ⟨x, hx⟩ := ne
    exact ⟨1, fun _ => 0, fun _ => x, fun _ => hx, fun _ h => (List.not_mem_nil h).elim⟩
  | cons i vs ih =>
    obtain ⟨m, slots, v, hm, agrees⟩ := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
    obtain ⟨x, hx, ix⟩ := fn.2.2 i (hv i (by simp))
    refine ⟨m+1, rebind (M := M) i slots, push x v, push_mem hx hm, ?_⟩
    intro j hj
    by_cases eq : j = i
    · simpa only [eq, rebind, ite_true, push_zero] using ix
    · simp only [rebind, ite_eq_right eq, push_succ]
      exact agrees j ((List.mem_cons.mp hj).resolve_left eq)

/-- External well-foundedness of M's natural numbers only.
This is stronger than the internal predicate `M.IsOmega ω`. -/
def OmegaStandard (M : Structure.{u}) (ω : M.Domain) : Prop :=
  ∀ i, M.mem i ω → Acc M.mem i

include zf in
theorem internal_tv (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    (tr : M.TransitiveSet A) (code : RelationCoding M A W r)
    (pred : Spred_d I c A W R) (codes : Scode_d I ω C)
    (ne : ∃ x, M.mem x X) (el : Elem M r A X) : Stv_d I ω c A C X := by
  rintro a i f ha hi hf ⟨x, g, hx, upd, sx⟩
  obtain ⟨n, F, l, prog⟩ := (codes a).mp ha
  obtainₛ E, space := ⟪ω ⟶ A⟫ using I
  obtain ⟨H, table⟩ := seval_exists_l I zf A R E F prog.2.1.2.1.1
  have acc := std l (hw.transitive (ZF.modelsKP zf) n prog.2.1.1 l prog.2.2)
  obtain ⟨vars, hv, reified⟩ :=
    reify_step I zf tr code pred prog.2.1 space table acc prog.2.2
  obtain ⟨m, slots, v, vx, agrees⟩ := name_slots I hf ne vars hv
  obtain ⟨φ, truth⟩ := reified (m+1) (rebind (M := M) i slots)
  have fn := hf.mono_target_l I el.1
  have read (y q : M.Domain) (hy : M.mem y A) (qu : Senv_update_d I f i y q) :
      Satisfies_d I ω c a q ↔ Sat M r A φ (push y v) :=
    (satisfies_decode_l I zf.1 pred.1 prog space).trans
      (truth q ((space q).mpr (qu.function_l I fn hi hy)) _ (rebind_agree I qu agrees))
  obtain ⟨y, hy, sy⟩ :=
    (tarskiVaught M r A X el.1).mp el φ v vx ⟨x, hx, (read x g hx upd).mp sx⟩
  obtain ⟨q, qu, _⟩ := senv_update_exists_l I zf hf hi hy
  exact ⟨y, q, hy, qu, (read y q (el.1 y hy) qu).mpr sy⟩

include zf in
/-- Converse to internal-to-external elementarity. Only the ambient
carrier A, not the elementary substructure X, must be transitive. -/
theorem Elem.internal (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    (tr : M.TransitiveSet A) (ne : ∃ x, M.mem x A) (wa : Sub M W A)
    (code : RelationCoding M A W r) (el : Elem M r A X) :
    InternalElem I ω A W X := by
  obtain ⟨x, hx⟩ := ne
  have xn : ∃ x, M.mem x X := by
    obtain ⟨y, hy, _⟩ := (tarskiVaught M r A X el.1).mp el
      (.eq 0 0 : Form 1) (fun _ => x) (fun j => Fin.elim0 j) ⟨x, hx, by rw [Sat]⟩
    exact ⟨y, hy⟩
  obtain ⟨c, R, pred⟩ := spred_exists_l I zf ⟨x, hx⟩ wa
  obtain ⟨d, S, sub⟩ := smdl_substructure_l I zf pred.1 el.1 xn
  obtain ⟨C, codes⟩ := scode_exists_l I zf hw
  exact ⟨c, R, d, S, pred, sub, selem_of_tv_l I zf sub codes
    (internal_tv I zf hw std tr code pred codes xn el)⟩

theorem internalElem_iff (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    {θ : M.Domain} (lim : M.IsLimitOrdinal θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP zf)) θ A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP zf)) W A) :
    InternalElem I ω A W X ↔ Elem M (fun x y => Rd_entry_d x y W) A X := by
  have tr := v_transitive_l _ rank
  obtain ⟨α, ha⟩ := lim.2.1
  exact ⟨InternalElem.external I zf hw tr,
    Elem.internal I zf hw std tr ⟨α, ZF.v_ordinal_mem_l _ zf rank ha⟩
      (relation_subset zf lim rank rel) (coding_of_relation (ZF.modelsKP zf) rel)⟩

theorem internalCond_iff (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    {θ : M.Domain} (lim : M.IsLimitOrdinal θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP zf)) θ A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP zf)) W A)
    (k : Kind) (δ : M.Domain) (params : List M.Domain) :
    InternalCond I k ω δ A W params X ↔
      XCond I k ω δ (fun x y => Rd_entry_d x y W) A params X :=
  and_congr (internalElem_iff I zf hw std lim rank rel) Iff.rfl

end UltimateL.Prelim
