import UltimateL_CaptureReflection
import YesMetaZFC.SetTheory.CumulativeClosure

/-!
# Poveda 2.8.1: the source club argument

For an internal family a of bad models on B, nonstationarity gives
a scalar function witnessing avoidance. It need not be definably
selected. We transfer the *existence* of a graph avoiding the family by
an explicit finite formula and prove that X ∩ B cannot belong to a.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ A B X Y J D T G L R S N b E V P c : M.Domain}
    {r : M.Domain → M.Domain → Prop}

section Coding
variable {n m : Nat}

/-- Parameter substitution, also under binders. -/
def reindex : {n m : Nat} → Form n → (Fin n → Fin m) → Form m
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .rel i j, f => .rel (f i) (f j)
  | _, _, .neg φ, f => .neg (reindex φ f)
  | _, _, .conj φ ψ, f => .conj (reindex φ f) (reindex ψ f)
  | _, _, .ex φ, f => .ex (reindex φ (push 0 (fun i => (f i).succ)))

theorem sat_reindex (φ : Form n) (f : Fin n → Fin m)
    (a : Fin n → M.Domain) (b : Fin m → M.Domain) (hf : ∀ i, b (f i) = a i) :
    Sat M r A (reindex φ f) b ↔ Sat M r A φ a := by
  induction φ generalizing m with
  | eq | mem | rel => simp only [reindex, Sat, hf]
  | neg φ ih => simp only [reindex, Sat, ih f a b hf]
  | conj φ ψ ih jh => simp only [reindex, Sat, ih f a b hf, jh f a b hf]
  | ex φ ih =>
    simp only [reindex, Sat]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply ih _ _ _
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [push_succ, hf]

private def atEdge (x y g : Fin n) : Form n :=
  reindex edgeF (push y (push x (fun _ => g)))

private theorem sat_atEdge (K : M.Models KP) (tr : M.TransitiveSet A)
    (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) A) (x y g : Fin n) :
    Sat M r A (atEdge x y g) a ↔ M.PairMember (kp_pair_l K) (a x) (a y) (a g) := by
  refine (sat_reindex edgeF _ (edgeArgs (a y) (a x) (a g)) a ?_).trans
    (edgeSat K tr (ha x) (ha g) (ha y))
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun _ => ?_) j
  rfl

private def everyF (p : Form (n + 1)) : Form n := .neg (.ex (.neg p))
private def impF (p q : Form n) : Form n := .neg (.conj p (.neg q))
private theorem sat_everyF (p : Form (n + 1)) (a : Fin n → M.Domain) :
    Sat M r A (everyF p) a ↔ ∀ x, M.mem x A → Sat M r A p (push x a) := by
  simp only [everyF, Sat]
  exact ⟨fun h x hx => Classical.byContradiction (fun no => h ⟨x, hx, no⟩),
    fun h ⟨x, hx, no⟩ => no (h x hx)⟩
private theorem sat_impF (p q : Form n) (a : Fin n → M.Domain) :
    Sat M r A (impF p q) a ↔ (Sat M r A p a → Sat M r A q a) := by
  simp only [impF, Sat]
  exact ⟨fun h hp => Classical.byContradiction (fun hn => h ⟨hp, hn⟩),
    fun h n => n.2 (h n.1)⟩

end Coding

section Club
variable (K : M.Models KP)
local notation "I₀" => kp_pair_l K
variable {F a t s y : M.Domain}

private def args (F a S B : M.Domain) : Fin 4 → M.Domain :=
  push F (push a (push S (fun _ => B)))

/-- Free variables are s,t,F,a,S,B.  No functionality formula is needed:
the transferred relation must hit B, but miss t, at the argument s. -/
private def avoidsF : Form 6 :=
  .conj (.mem 0 4)
    (.conj (everyF (everyF (impF (atEdge 1 0 2) (.mem 0 3))))
      (.conj (.ex (.conj (.mem 0 6) (atEdge 1 0 3)))
        (everyF (impF (.mem 0 2) (.neg (atEdge 1 0 3))))))

def Avoids (I : 𝒞.Interpretation M) (A S B F t s : M.Domain) : Prop :=
  M.mem s S ∧
  (∀ i, M.mem i A → ∀ y, M.mem y A → M.PairMember I i y s → M.mem y t) ∧
  (∃ y, M.mem y B ∧ M.PairMember I s y F) ∧
  (∀ y, M.mem y t → ¬M.PairMember I s y F)

private theorem sat_avoids (tr : M.TransitiveSet A)
    (fa : M.mem F A) (aa : M.mem a A) (sa : M.mem S A) (ba : M.mem B A)
    (ta : M.mem t A) (sA : M.mem s A) :
    Sat M r A avoidsF (push s (push t (args F a S B))) ↔ Avoids I₀ A S B F t s := by
  let u := push s (push t (args F a S B))
  have hu : ∀ i, M.mem (u i) A :=
    push_mem sA (push_mem ta (push_mem fa (push_mem aa (push_mem sa (fun _ => ba)))))
  simp only [avoidsF, Sat, sat_everyF, sat_impF]
  constructor
  · rintro ⟨h, sub, ⟨y, ya, yb, ey⟩, no⟩
    refine ⟨h, ?_, ⟨y, yb, (sat_atEdge K tr _ (push_mem ya hu) 1 0 3).mp ey⟩, ?_⟩
    · intro i ia z za e
      exact sub i ia z za ((sat_atEdge K tr _ (push_mem za (push_mem ia hu)) 1 0 2).mpr e)
    · intro z zt e
      have za := tr t ta z zt
      exact no z za zt ((sat_atEdge K tr _ (push_mem za hu) 1 0 3).mpr e)
  · rintro ⟨h, sub, ⟨y, yb, ey⟩, no⟩
    have ya := tr B ba y yb
    refine ⟨h, ?_, ⟨y, ya, yb, (sat_atEdge K tr _ (push_mem ya hu) 1 0 3).mpr ey⟩, ?_⟩
    · intro i ia z za e
      exact sub i ia z za ((sat_atEdge K tr _ (push_mem za (push_mem ia hu)) 1 0 2).mp e)
    · intro z za zt e
      exact no z zt ((sat_atEdge K tr _ (push_mem za hu) 1 0 3).mp e)

private def avoidsAllF : Form 4 := everyF (impF (.mem 0 2) (.ex avoidsF))

private theorem sat_avoidsAll (tr : M.TransitiveSet A)
    (fa : M.mem F A) (aa : M.mem a A) (sa : M.mem S A) (ba : M.mem B A) :
    Sat M r A avoidsAllF (args F a S B) ↔
    ∀ t, M.mem t a → ∃ s, Avoids I₀ A S B F t s := by
  simp only [avoidsAllF, sat_everyF, sat_impF, Sat]
  constructor
  · intro h t ht
    have ta := tr a aa t ht
    obtain ⟨s, hs, ok⟩ := h t ta ht
    exact ⟨s, (sat_avoids K tr fa aa sa ba ta hs).mp ok⟩
  · intro h t ta ht
    obtain ⟨s, hs⟩ := h t ht
    have hsa := tr S sa s hs.1
    exact ⟨s, hsa, (sat_avoids K tr fa aa sa ba ta hsa).mpr hs⟩


/-- An elementary trace cannot lie in an avoided family.  The avoiding
graph need not belong to X: elementarity first chooses a new graph. -/
theorem trace_avoids (tr : M.TransitiveSet A) (ex : Elem M r A X)
    (std : Omega_std_d ω) (seq : Fseq_space_d I₀ ω B S)
    (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X) (tj : Trace M X B J)
    (fa : M.mem F A) (avoid : ∀ t, M.mem t a → ∃ s, Avoids I₀ A S B F t s) :
    ¬ M.mem J a := by
  intro ja
  have tv := (tarskiVaught M r A X ex.1).mp ex (n := 3)
  have aa := ex.1 a ax
  have sa := ex.1 S sx
  have ba := ex.1 B bx
  obtain ⟨g, gx, hg⟩ := tv avoidsAllF (push a (push S (fun _ => B)))
    (push_mem ax (push_mem sx (fun _ => bx)))
    ⟨F, fa, (sat_avoidsAll K tr fa aa sa ba).mpr avoid⟩
  obtain ⟨w, ws, sub, ⟨z, zb, wz⟩, no⟩ :=
    (sat_avoidsAll K tr (ex.1 _ gx) aa sa ba).mp hg J ja
  have wa := tr S sa w ws
  obtain ⟨n, hn, fw⟩ := (seq w).mp ws
  obtain ⟨d, num⟩ := std n hn
  have wx : M.mem w X := by
    apply tuple_mem K ex tr wa num
    refine ⟨fw.1, fw.2.1, ?_⟩
    intro i hi
    obtain ⟨y, yb, edge⟩ := fw.2.2 i hi
    have ia : M.mem i A := by
      obtain ⟨p, ⟨t, u, ht, _, pp⟩, pg⟩ := edge
      exact tr _ (tr p (tr w wa p pg) _ ((pp t).mpr (Or.inl rfl))) _ ((ht _).mpr rfl)
    exact ⟨y, tj.left y (sub i ia y (tr B ba y yb) edge), edge⟩
  have za := tr B ba z zb
  let hit : Form 4 := .conj (.mem 0 3) (atEdge 1 0 2)
  let v := push w (push g (fun _ : Fin 1 => B))
  have hv : ∀ i, M.mem (v i) X := push_mem wx (push_mem gx (fun _ => bx))
  have hhit (y) (ya : M.mem y A) :
      Sat M r A hit (push y v) ↔ M.mem y B ∧ M.PairMember I₀ w y g := by
    simp only [hit, Sat]
    exact and_congr Iff.rfl
      (sat_atEdge K tr _ (push_mem ya (fun i => ex.1 _ (hv i))) 1 0 2)
  obtain ⟨y, yx, hy⟩ := tv hit v hv ⟨z, za, (hhit z za).mpr ⟨zb, wz⟩⟩
  obtain ⟨yb, edge⟩ := (hhit y (ex.1 _ yx)).mp hy
  exact no y ((tj y).mpr ⟨yx, yb⟩) edge

end Club

theorem nonstationary_graph (Z : M.Models ZF) {a : M.Domain}
    (seq : Fseq_space_d I ω B S) (ne : ∃ b, M.mem b B)
    (sub : ∀ t, M.mem t a → Sub M t B)
    (ns : ¬Fs_stationary_d I ω B S a) :
    ∃ F, M.IsSetFunctionFromTo I F S B ∧ ∀ t, M.mem t a → ¬ Fs_closed_d I ω F t := by
  apply Classical.byContradiction
  intro fail
  have witness (F : M.Domain) (ff : M.IsSetFunctionFromTo I F S B) :
      ∃ t, M.mem t a ∧ Fs_closed_d I ω F t := by
    apply Classical.byContradiction
    exact fun h => fail ⟨F, ff, fun t ht hc => h ⟨t, ht, hc⟩⟩
  obtain ⟨b, bb⟩ := ne
  obtain ⟨G, fg, _⟩ := ZF.exists_constantFunction Z I (source := S) bb
  obtain ⟨t, ht, _⟩ := witness G fg
  exact ns ⟨seq, sub, ⟨t, ht⟩, witness⟩

theorem avoids_of_not_closed {F t : M.Domain}
    (seq : Fseq_space_d I ω B S) (ff : M.IsSetFunctionFromTo I F S B)
    (tb : Sub M t B) (nc : ¬ Fs_closed_d I ω F t) :
    ∃ s, Avoids I A S B F t s := by
  apply Classical.byContradiction
  intro no
  apply nc
  intro n s y nw fs edge
  apply Classical.byContradiction
  intro ny
  refine no ⟨s, (seq s).mpr ⟨n, nw, fs.mono_target_l I tb⟩,
    fun _ _ _ _ e => fs.output_mem_of_pairMember e,
    ⟨y, ff.output_mem_of_pairMember edge, edge⟩, ?_⟩
  intro z zt e
  exact ny ((ff.1.2 s z y e edge) ▸ zt)

theorem graph_in_rank (Z : M.Models ZF) {θ F : M.Domain}
    (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (sa : M.mem S A) (ba : M.mem B A)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F S B) :
    M.mem F A := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨P', prod⟩ := ZF.exists_cartesianProduct Z J S B
  apply v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim sa ba prod)
  intro p hp
  obtain ⟨s, z, e⟩ := ff.1.1 p hp
  have pe : M.PairMember J s z F := ⟨p, e, hp⟩
  exact (prod p).mpr ⟨s, ff.input_mem_of_pairMember pe, z, ff.output_mem_of_pairMember pe, e⟩

section Source
variable (C : M.Models ZFC)
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable {θ a : M.Domain}

/-- This form avoids the inaccurate implication that every set containing
a club must itself be closed. -/
theorem trace_outside_nonstationary
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (ex : Elem M r A X) (std : Omega_std_d ω)
    (seq : Fseq_space_d I₀ ω B S) (ne : ∃ b, M.mem b B)
    (sub : ∀ t, M.mem t a → Sub M t B)
    (ns : ¬Fs_stationary_d I₀ ω B S a)
    (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X) (tj : Trace M X B J) :
    ¬ M.mem J a := by
  let Z := ZFC.models_zf_l C
  obtain ⟨F, ff, avoid⟩ := nonstationary_graph Z seq ne sub ns
  exact trace_avoids (ZF.modelsKP Z) (v_transitive_l I₀ rank) ex std seq ax sx bx tj
    (graph_in_rank Z rank lim (ex.1 _ sx) (ex.1 _ bx) ff)
    (fun t ht => avoids_of_not_closed seq ff (sub t ht) (avoid t ht))

/-- The *small* bad family at the old cutoff. It is not assumed to be
the complement of the good family on the whole powerset. -/
def BadFamily (I : 𝒞.Interpretation M) (k : Kind) (ω δ : M.Domain)
    (r : M.Domain → M.Domain → Prop) (B E a : M.Domain) : Prop :=
  ∀ t, M.mem t a ↔ Elem M r B t ∧ Small I k ω δ t ∧ ¬Good I k ω δ r B E t

theorem good_trace
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    {names : List M.Domain} (hx : XCond I₀ k ω δ r A names X)
    (std : Omega_std_d ω) (seq : Fseq_space_d I₀ ω B S) (ne : ∃ b, M.mem b B)
    (bad : BadFamily I₀ k ω δ r B E a)
    (ns : ¬Fs_stationary_d I₀ ω B S a)
    (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X) (tj : Trace M X B J) :
    Good I₀ k ω δ r B E J := by
  let Z := ZFC.models_zf_l C
  have ba : Sub M B A := v_transitive_l I₀ rank B (hx.1.1 _ bx)
  apply Classical.byContradiction
  intro no
  exact trace_outside_nonstationary C rank lim hx.1 std seq ne
    (fun t ht => ((bad t).mp ht).1.1) ns ax sx bx tj
    ((bad J).mpr ⟨hx.1.trace ba bx tj, hx.2.2.mono Z tj.left, no⟩)

/-- Conditional form of Lemma 2.8. The small bad family a must be
internally represented, named and nonstationary. No avoiding function,
local good witness or global extension is assumed. -/
theorem lemma_2_8_of_nonstationary
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω δ)
    (card : M.IsCardinal I₀ δ) (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (vb : V_d I₀ b B) (vr : V_d I₀ δ R) (db : M.mem δ b) (below : Sub M E R)
    (sk : SkolemGraph I₀ ω A D T G r)
    {names : List M.Domain} (hx : XCond I₀ k ω δ r A names X)
    (seq : Fseq_space_d I₀ ω B S)
    (bad : BadFamily I₀ k ω δ r B E a) (ns : ¬Fs_stationary_d I₀ ω B S a)
    (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X)
    (code : BoundedGraphs I₀ ω A X R B T G r) :
    ∃ Y, XCond I₀ k ω δ r A names Y ∧ EndExt M δ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨J, tj⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X B
  have ba : Sub M B A := v_transitive_l I₀ rank B (hx.1.1 _ bx)
  have good := good_trace C rank lim hx std seq ⟨δ, ZF.v_ordinal_mem_l I₀ Z vb db⟩
    bad ns ax sx bx tj
  exact capture_lift C hw std above card vb vr db ba below sk hx tj good code
end Source
end UltimateL.CaptureModel
