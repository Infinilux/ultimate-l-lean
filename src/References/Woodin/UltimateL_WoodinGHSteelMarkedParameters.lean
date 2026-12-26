import UltimateL_WoodinGHSteelMarkedCompiler
import UBScaleLexOrder
import UltimateL_WoodinGHSteelTrangRealHull

/-! Three fixed real parameters with no names in the object language. The
first predicate is the finite (hence Borel) *unordered* set {x,f,g}. Its
elements are individually recoverable in HC: in lexicographic order each
is the minimum, the maximum, or the unique non-extremal element. Thus
a finite syntactic profile recovers the original *ordered* tuple even
with coincident parameters. The second predicate remains the witness. -/
namespace UltimateL.Intro.RankMarker.SteelMarked
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

abbrev IsTri (A x f g : M.Domain) : Prop := ∀ a, M.mem a A ↔ a=x ∨ a=f ∨ a=g

private theorem four_false {T : Type} {inA : T → Prop} {lt : T → T → Prop} {x f g}
    (tri : ∀ a, inA a ↔ a=x ∨ a=f ∨ a=g)
    (ir : ∀ a, inA a → ¬ lt a a) (tr : ∀ a b c, inA a → inA b → inA c → lt a b → lt b c → lt a c)
    {a b c d} (aa : inA a) (bb : inA b) (cc : inA c) (dd : inA d)
    (ab : lt a b) (bc : lt b c) (cd : lt c d) : False := by
  have ac := tr _ _ _ aa bb cc ab bc
  have bd := tr _ _ _ bb cc dd bc cd
  have ad := tr _ _ _ aa cc dd ac cd
  have ne {s t} (sa : inA s) (st : lt s t) : s≠t := fun e => ir s sa (e ▸ st)
  have h₁ := ne aa ab
  have h₂ := ne aa ac
  have h₃ := ne aa ad
  have h₄ := ne bb bc
  have h₅ := ne bb bd
  have h₆ := ne cc cd
  rcases (tri a).mp aa with rfl|rfl|rfl <;> rcases (tri b).mp bb with hb|hb|hb <;>
    rcases (tri c).mp cc with hc|hc|hc <;> rcases (tri d).mp dd with hd|hd|hd <;> grind

def HasSide {T : Type} (mem : T → Prop) (lt : T → T → Prop) (before : Bool) (a : T) : Prop :=
  ∃ b, mem b ∧ (if before then lt b a else lt a b)

private theorem profile_inj {T : Type} {inA : T → Prop} {lt : T → T → Prop} {x f g}
    (tri : ∀ a, inA a ↔ a=x ∨ a=f ∨ a=g) (total : ∀ a b, inA a → inA b → a=b ∨ lt a b ∨ lt b a)
    (ir : ∀ a, inA a → ¬ lt a a) (tr : ∀ a b c, inA a → inA b → inA c → lt a b → lt b c → lt a c)
    {a b} (aa : inA a) (bb : inA b)
    (equal : ∀ k, HasSide inA lt k a ↔ HasSide inA lt k b) : a=b := by
  have no {u v} (hu : inA u) (hv : inA v) (h : lt u v)
      (eqv : ∀ k, HasSide inA lt k u ↔ HasSide inA lt k v) : False := by
    obtain ⟨r,hr,ru⟩ := (eqv true).mpr ⟨u,hu,h⟩
    obtain ⟨s,hs,vs⟩ := (eqv false).mp ⟨v,hv,h⟩
    exact four_false tri ir tr hr hu hv hs ru h vs
  rcases total a b aa bb with e|h|h
  · exact e
  · exact (no aa bb h equal).elim
  · exact (no bb aa h (fun k => (equal k).symm)).elim

private noncomputable def lexForm {n} (k i j : Fin n) : Kh_form_m n :=
  Kh_form_m.of_formula_l (lexPrefixLT_m (.bound k) (.bound k) (.bound i) (.bound j))
    (lexPrefixLT_m_freeClosed _ _ _ _ rfl rfl rfl rfl)

private theorem lex_delta {n} (a b c d : Term n) : (lexPrefixLT_m a b c d).IsDelta0 :=
  .existsMem _ (.conj (prefixAgreement_delta ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _))))))

include Z in
private theorem lex_read {n w A} (hw : M.IsOmega w) (k i j : Fin n) (v : Fin n → M.Domain)
    (vw : v k = w) (own : ∀ l, Kh_counted_d w (v l)) :
    Kh_truth_d A (Kh_counted_d w) (lexForm k i j) v ↔ LexPrefixLT w w (v i) (v j) := by
  refine (kh_delta0_truth_l Z.1 A gh_hc_trans _ _ (lex_delta ..) v own (gh_counted_omega_reals Z hw).1).trans ?_
  simpa only [Term.eval_bound,vw] using
    (lexPrefixLT_sat_l Z.1 (⟨v,fun _ => w⟩ : Env M _) (.bound k) (.bound k) (.bound i) (.bound j))

private noncomputable def sideF {n} (k i : Fin n) (before : Bool) : Kh_form_m n :=
  .existsE (.conj (.holds 0) (if before then lexForm k.succ 0 i.succ else lexForm k.succ i.succ 0))

include Z in
private theorem side_read {n w A} (hw : M.IsOmega w) (ah : ∀ b, M.mem b A → Kh_counted_d w b)
    (k i : Fin n) (v : Fin n → M.Domain) (vw : v k=w) (own : ∀ l, Kh_counted_d w (v l)) (before : Bool) :
    Kh_truth_d A (Kh_counted_d w) (sideF k i before) v ↔
      HasSide (fun b => M.mem b A) (LexPrefixLT w w) before (v i) := by
  cases before <;> constructor
  all_goals first | (rintro ⟨b,bh,ba,t⟩; refine ⟨b,ba,?_⟩) | (rintro ⟨b,ba,t⟩; have bh := ah b ba; refine ⟨b,bh,ba,?_⟩)
  all_goals first
    | exact (lex_read (A:=A) Z hw k.succ i.succ 0 (Fin.cases (motive:=fun _ => M.Domain) b v)
        (by simpa only [Fin.cases_succ] using vw) (Fin.cases bh own)).mp t
    | exact (lex_read (A:=A) Z hw k.succ i.succ 0 (Fin.cases (motive:=fun _ => M.Domain) b v)
        (by simpa only [Fin.cases_succ] using vw) (Fin.cases bh own)).mpr t
    | exact (lex_read (A:=A) Z hw k.succ 0 i.succ (Fin.cases (motive:=fun _ => M.Domain) b v)
        (by simpa only [Fin.cases_succ] using vw) (Fin.cases bh own)).mp t
    | exact (lex_read (A:=A) Z hw k.succ 0 i.succ (Fin.cases (motive:=fun _ => M.Domain) b v)
        (by simpa only [Fin.cases_succ] using vw) (Fin.cases bh own)).mpr t

private def withSign {n} (b : Bool) (p : Kh_form_m n) : Kh_form_m n := if b then p else .neg p

private theorem withSign_read {n} (b : Bool) (p : Kh_form_m n) (H : M.Domain → Prop) (A)
    (v : Fin n → M.Domain) : Kh_truth_d A H (withSign b p) v ↔ (Kh_truth_d A H p v ↔ b=true) := by
  cases b <;> simp [withSign,Kh_truth_d]

noncomputable def mark {n} (k i : Fin n) (b : Bool → Bool) : HcTwoFormula n :=
  two false (.conj (.holds i) (.conj (withSign (b true) (sideF k i true))
                                     (withSign (b false) (sideF k i false))))

noncomputable def shape (A w r : M.Domain) (b : Bool) : Bool :=
  @decide (HasSide (fun t => M.mem t A) (LexPrefixLT w w) b r) (Classical.propDecidable _)

include Z in
theorem mark_read {n w R A x f g r} (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (tri : IsTri A x f g) (ra : M.mem r A) (k i : Fin n) (v : Fin n → M.Domain)
    (vw : v k = w) (own : ∀ j, Kh_counted_d w (v j)) (E) :
    (mark k i (shape A w r)).truth (Kh_counted_d w) A E v ↔ v i=r := by
  let L := LexPrefixLT (M:=M) w w
  have fn a (ha : M.mem a A) := fn0_of_function_l K ((real.2 _).mp (sub a ha))
  have ah a (ha : M.mem a A) := (gh_counted_omega_reals Z real.1).2 a (fn a ha)
  let ow := real.1.isOrdinal K
  have total a b (ha : M.mem a A) (hb : M.mem b A) : a=b ∨ L a b ∨ L b a := by
    rcases lex_prefix_trichotomy Z ow ow (fun _ h=>h) (fun _ h=>h) (fn a ha) (fn b hb) with eq | lt | gt
    · exact Or.inl (agreement_on_domain_eq Z (fn a ha) (fn b hb) eq)
    · exact .inr (.inl lt)
    · exact .inr (.inr gt)
  have ir a (ha : M.mem a A) : ¬ L a a := lex_prefix_irrefl Z (fn a ha)
  have tr a b c (aa : M.mem a A) (bb : M.mem b A) (cc : M.mem c A) :
      L a b → L b c → L a c := lex_prefix_trans Z ow ow (fun _ h=>h) (fun _ h=>h) (fun _ h=>h)
          (fn a aa) (fn b bb) (fn c cc)
  have tag (b : Bool) : Kh_truth_d A (Kh_counted_d w)
      (withSign (shape A w r b) (sideF k i b)) v ↔
      (HasSide (fun t => M.mem t A) L b (v i) ↔ HasSide (fun t => M.mem t A) L b r) := by
    rw [withSign_read,side_read Z real.1 ah k i v vw own b]
    simp only [shape,decide_eq_true_eq,L]
  rw [mark,two_read]
  change (M.mem (v i) A ∧ _ ∧ _) ↔ _
  simp only [Bool.false_eq_true,ite_false]
  rw [tag true,tag false]
  constructor
  · rintro ⟨va,h₁,h₀⟩
    exact profile_inj tri total ir tr va ra (fun b => Bool.rec h₀ h₁ b)
  · intro e
    rw [e]
    exact ⟨ra,Iff.rfl,Iff.rfl⟩

end UltimateL.Intro.RankMarker.SteelMarked
