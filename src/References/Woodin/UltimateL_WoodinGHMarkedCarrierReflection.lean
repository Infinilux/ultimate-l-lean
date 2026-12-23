import UltimateL_WoodinGHPositiveCarrierDigits
import UltimateL_WoodinGHSuslinNarrow
import UltimateL_WoodinGHUnpresentedTests

/-! Isolate the exact application of bounded witness reflection at the marked
graph. The witness to reflect is a single two-member capsule. Its bounded
matrix uses the original three reals and the actual Baire space, but does
not use the input graph, a scale, a choice of names, or a set-of-reals oracle.
The ordinary projection obtained below is a tree for the membership-edge
code, not yet a tree for the literal marked witness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghDigitTrace_m {n} (E R x f g : Term n) : Formula 1 n :=
  rt_lower_m (ghTraceReal decode decode_closed) E R (fun i => [x,f,g].get i)

theorem ghDigitTrace_m_freeClosed {n} (E R x f g : Term n)
    (a : E.freeSupport = []) (b : R.freeSupport = []) (c : x.freeSupport = [])
    (d : f.freeSupport = []) (h : g.freeSupport = []) : (ghDigitTrace_m E R x f g).FreeClosed :=
  rt_lower_closed_l _ E R _ a b (Fin.cases c (Fin.cases d (Fin.cases h (fun j => j.elim0))))

attribute [local simp] ghDigitTrace_m_freeClosed

theorem ghDigitTrace_sat_l (ext : Extensional M) {n} (ρ : Env M n) (E R x f g : Term n) :
    Formula.satisfies ρ (ghDigitTrace_m E R x f g) ↔
      GhFixedGoal (M:=M) (x.eval ρ) (f.eval ρ) (g.eval ρ) (E.eval ρ) (R.eval ρ) := by
  have eq : (fun i : Fin 3 => ([x,f,g].get i).eval ρ) = fun i => [x.eval ρ,f.eval ρ,g.eval ρ].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  exact (rt_lower_sat_l ext _ ρ E R _).trans (Iff.of_eq (congrArg (Rt_truth_d (E.eval ρ) (R.eval ρ) _) eq))

set_predicate GhMarkedCapsule / ghMarkedCapsule_m (H R x f g) in M using Z.1 :=
  ⟪∃ E ∈ H, ∃ N ∈ H, (∀ a ∈ E, a ∈ R) ∧ (∀ a ∈ N, a ∈ R) ∧
    (∀ a ∈ R, a ∈ N ↔ a ∉ E) ∧ ghDigitTrace_sat_l(E,R,x,f,g)⟫

theorem gh_marked_capsule_bounded {n} (H R x f g : Term n) :
    (ghMarkedCapsule_m H R x f g).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.forallMem _ (.mem _ _))
    (.conj (.forallMem _ (.mem _ _)) (.conj (.forallMem _ (.iff (.mem _ _) (.neg (.mem _ _))))
      (rt_lower_delta_l ..)))))

/-- Membership of H in a transitive real-named carrier whose edge relation
has an ordinary Suslin code. Distinct names may denote the same object.
No claim that the name-to-value map is Suslin or ordinal-definable. -/
def GhPositiveCarrier (w R f g H : M.Domain) : Prop :=
  ∃ T P F α B, M.mem H T ∧ Wc_map_d R P T F ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    M.IsOrdinal α ∧ M.MemberSubset B R ∧ GhOrdinaryProjection Z w α B ∧
    ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)

/-- Only the one-sided carrier consequence of Sigma₁ reflection with
parameters R,x,f,g. This is a hypothesis on *bounded formulas*, not
an assertion that the literal solution of the marked test is Suslin. -/
def GhBoundedCarrierReflection (w R x f g : M.Domain) : Prop :=
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  ∀ p : Formula 1 5, p.FreeClosed → p.IsDelta0 →
    (∃ H, Formula.satisfies (env.push H) p) →
    ∃ H, Formula.satisfies (env.push H) p ∧ GhPositiveCarrier Z w R f g H

/-- All occurrences of the low relation P are positive. Each requested
row is the uniquely specified row of a single real d, not an arbitrary
sequence parameter. -/
def GhPackedPositiveColumn (w R f g d P e x : M.Domain) : Prop :=
  ∃ c, M.mem c R ∧ Rd_entry_d c e P ∧ ∀ n, M.mem n w → ∀ i k,
    Rd_entry_d n i f → Rd_entry_d n k g → Rd_entry_d i k x →
    ∃ a, GhPackedRow w f g d n a ∧ Rd_entry_d a c P

include Z in
private theorem packed_column_iff {w R f g D d P e x : M.Domain}
    (digits : Fn0_d w R D)
    (pack : ∀ i a, Rd_entry_d i a D ↔ M.mem i w ∧ GhPackedRow w f g d i a) :
    (∃ c, M.mem c R ∧ Rd_entry_d c e P ∧ GhPositiveDigits (M:=M) w f g D P x c) ↔
      GhPackedPositiveColumn (M:=M) w R f g d P e x := by
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h n nw i k ni nk ik
    obtain ⟨a,_,na⟩ := digits.2.1 n nw
    exact ⟨a,((pack n a).mp na).2,h n nw i k a ni nk ik na⟩
  · intro h n nw i k a ni nk ik na
    obtain ⟨b,rb,bc⟩ := h n nw i k ni nk ik
    obtain rfl := (fn0_function_l K digits).1.2 n a b na ((pack n b).mpr ⟨nw,rb⟩)
    exact bc

/-- Genuine fixed marked start, one bounded reflection, and then only
two positive projections over the same narrowed tree of actual edges.
No homogeneity, measure cover, or Suslin presentation of E is assumed. -/
theorem gh_reflected_marked_digit_columns {w R x f g θ : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (idx : Kc_index_d J w f g)
    (th : Theta J R θ) (reflects : GhBoundedCarrierReflection Z w R x f g)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ E P B β d e ne, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      M.mem β θ ∧ M.MemberSubset B R ∧ GhOrdinaryProjection Z w β B ∧
      (∀ a b, M.mem a R → M.mem b R → (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)) ∧
      M.mem d R ∧ M.mem e R ∧ M.mem ne R ∧ ∀ y, M.mem y R →
        (M.mem y E ↔ GhPackedPositiveColumn (M:=M) w R f g d P e y) ∧
        (¬ M.mem y E ↔ GhPackedPositiveColumn (M:=M) w R f g d P ne y) := by
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  let p : Formula 1 5 := ghMarkedCapsule_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have rd H : Formula.satisfies (env.push H) p ↔ GhMarkedCapsule (M:=M) H R x f g :=
    ghMarkedCapsule_sat_l Z (env.push H) .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have ex : ∃ H, Formula.satisfies (env.push H) p := by
    obtain ⟨E,er,pass⟩ := start
    obtainₛ N,nr := ⟪a ∈ R | a ∉ E⟫
    obtainₛ H,two := ⟪{E,N}⟫
    exact ⟨H,(rd H).mpr ⟨E,(two E).mpr (.inl rfl),N,(two N).mpr (.inr rfl),er,
      (fun a an => ((nr a).mp an).1),(fun a ar => (nr a).trans (and_iff_right ar)),pass⟩⟩
  obtain ⟨H,hp,T,P,F,α,B,ht,wf,edge,oa,br,projection,read⟩ := reflects p
    (ghMarkedCapsule_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) (gh_marked_capsule_bounded ..) ex
  obtain ⟨E,eh,N,nh,er,nr,comp,pass⟩ := (rd H).mp hp
  obtain ⟨D,e,ne,digits,ere,nre,both⟩ := gh_positive_digit_dual Z real choice idx wf edge
    (wf.transitive H ht E eh) (wf.transitive H ht N nh) er (fun y =>
      ⟨fun yn => ⟨nr y yn,(comp y (nr y yn)).mp yn⟩,fun ⟨yr,no⟩ => (comp y yr).mpr no⟩)
  obtain ⟨d,dr,pack⟩ := gh_encode_packed_chart Z real idx (fn0_function_l K digits)
  obtain ⟨β,bt,tree⟩ := gh_small_suslin_projection Z real th oa projection
  refine ⟨E,P,B,β,d,e,ne,er,pass,bt,br,tree,read,dr,ere,nre,?_⟩
  intro y yr
  exact ⟨((both y yr).1).trans (packed_column_iff Z digits pack),
    ((both y yr).2).trans (packed_column_iff Z digits pack)⟩

#print axioms gh_marked_capsule_bounded
#print axioms gh_reflected_marked_digit_columns
end UltimateL.Intro.RankMarker
