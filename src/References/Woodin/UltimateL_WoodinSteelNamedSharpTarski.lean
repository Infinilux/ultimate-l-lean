import UltimateL_WoodinSteelNamedSharpWitness
/-! Finite set and term parameters in the Tarski--Vaught argument are formed
in the model. Its internal finite sequences are translated to actual finite
tuples only under the explicit standard-omega hypothesis. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate FinInsert / finInsert_m (B a t) in M :=
  ⟪∀ u, u ∈ t ↔ u ∈ B ∨ Formula.satisfies_extensionalEq_iff_eq(u,a)⟫

include Z in
private theorem finite_closed (P : M.Domain → Prop) (dcl : UniqueClosed P)
    {n} (v : Fin n → M.Domain) (pv : ∀ i, P (v i)) {A} (spec : ∀ x, M.mem x A ↔ ∃ i, v i=x) : P A := by
  induction n generalizing A with
  | zero =>
    let φ : UnarySchema 0 := ⟨closedₛ[num0_closed_l 0 .newest rfl] num0_m 0 .newest⟩
    let σ : Env M 0 := ⟨Fin.elim0,fun _ => A⟩
    have nA : Num_d 0 A := fun x h => by obtain ⟨i,_⟩ := (spec x).mp h; exact Fin.elim0 i
    exact dcl φ σ A (fun i => Fin.elim0 i) (fun y => (UnarySchema.read_open _ _ σ y).trans
      ((num0_sat_l Z.1 0 _ .newest).trans ⟨fun h => num_unique_l Z.1 h nA,fun eq => eq.symm ▸ nA⟩))
  | succ n ih =>
    obtain ⟨B,hs⟩ := wt_set_l K (fun i : Fin n => v i.succ)
    have pb := ih (fun i => v i.succ) (fun i => pv i.succ) hs
    have read x : M.mem x A ↔ M.mem x B ∨ x=v 0 := by
      rw [spec,hs]
      constructor
      · rintro ⟨i,rfl⟩
        exact Fin.cases (Or.inr rfl) (fun j => Or.inl ⟨j,rfl⟩) i
      · rintro (⟨j,rfl⟩|rfl)
        · exact ⟨j.succ,rfl⟩
        · exact ⟨0,rfl⟩
    let φ : UnarySchema 2 := ⟨closedₛ finInsert_m (.bound 1) (.bound 2) .newest⟩
    let σ : Env M 2 := ⟨Fin.cases B (fun _ => v 0),fun _ => A⟩
    exact dcl φ σ A (Fin.cases pb (fun _ => pv 0)) (fun y => (UnarySchema.read_open _ _ σ y).trans
      ((finInsert_sat_l Z.1 (σ.push y) (.bound 1) (.bound 2) .newest).trans
        ⟨fun h => Z.1.eq_of_same_members y A (fun x => (h x).trans (read x).symm),fun eq => eq.symm ▸ read⟩))

include Z in
private theorem finite_graph_closed (P : M.Domain → Prop) (dcl : UniqueClosed P) {n}
    {v : Fin n → M.Domain} (pv : ∀ i, P (v i)) {s}
    (seq : Wt_seq_d I v s) : P s := by
  obtain ⟨j,hj⟩ := wt_collect_l (fun i : Fin n => num_exists_l K i.val)
  obtain ⟨p,hp⟩ := wt_collect_l (fun i : Fin n => I.total (j i) (v i))
  have pj (i : Fin n) : P (j i) := by
    let φ : UnarySchema 0 := ⟨closedₛ[num0_closed_l i.val .newest rfl] num0_m i.val .newest⟩
    let σ : Env M 0 := ⟨Fin.elim0,fun _ => s⟩
    exact dcl φ σ _ (fun i => Fin.elim0 i) (fun y => (UnarySchema.read_open _ _ σ y).trans
      ((num0_sat_l Z.1 i.val (σ.push y) .newest).trans ⟨fun h => num_unique_l Z.1 h (hj i),fun eq => eq.symm ▸ hj i⟩))
  have pp (i : Fin n) : P (p i) := by
    let φ : UnarySchema 2 := ⟨closedₛ kpair0_m .newest (.bound 1) (.bound 2)⟩
    let σ : Env M 2 := ⟨Fin.cases (j i) (fun _ => v i),fun _ => s⟩
    exact dcl φ σ _ (Fin.cases (pj i) (fun _ => pv i)) (fun y => (UnarySchema.read_open _ _ σ y).trans
      ((kpair0_sat_l Z.1 (σ.push y) .newest (.bound 1) (.bound 2)).trans
        ⟨fun h => kpair_unique_l M Z.1 h (hp i),fun eq => eq.symm ▸ hp i⟩))
  apply finite_closed Z P dcl p pp
  intro a
  constructor
  · intro ha
    obtain ⟨k,x,px⟩ := seq.pairs a ha
    obtain ⟨i,ni,rfl⟩ := (seq.entries k x).mp ⟨a,px,ha⟩
    obtain rfl := num_unique_l Z.1 (hj i) ni
    exact ⟨i,kpair_unique_l M Z.1 (hp i) px⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,pa,ha⟩ := (seq.entries (j i) (v i)).mpr ⟨i,hj i,rfl⟩
    exact kpair_unique_l M Z.1 pa (hp i) ▸ ha

include Z in
/-- Derive every existential witness from unique-definability closure, on
the original named transitive Jensen seed. No honest elementary hull,
real-parameter OD well-order, or Wadge bound is an input. -/
theorem named_seed_tarski_vaught {n} (φ : UnarySchema n) (ρ : Env M n) {w S : M.Domain}
    (P : M.Domain → Prop) (dcl : UniqueClosed P) (sp : P S)
    (seed : ∀ a, M.mem a S → P a) (hw : M.IsOmega w) (standard : Omega_std_d w)
    (construct : ∀ x, La_d S x) (yes : ∃ x, φ.denote ρ x)
    (ps : ∀ i, P (ρ.bound i)) : ∃ x, φ.denote ρ x ∧ P x := by
  apply seed_ordinal_witness Z φ ρ P dcl sp _ construct yes ps
  intro s hs
  obtain ⟨m,mw,fn⟩ := (oa_seq_decode_l Z hw).mp hs
  obtain ⟨n,nn⟩ := standard m mw
  obtain ⟨v,read,sv⟩ := wt_seq_decode_l I K nn fn
  exact finite_graph_closed Z P dcl (fun i => seed _ (sv i)) read
#print axioms named_seed_tarski_vaught
end UltimateL.Intro.RankMarker.SteelCaseTwo
