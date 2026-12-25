import UltimateL_WoodinIssue30TowerFormula
/-!
# Issue 30: tree production for arbitrary ground models

The input is the internal two-step and tower formula for the given
predicate. In countable models the preceding modules identify those
formulas, in both directions, with the two semantic point tests.
Only at that stage is an enumeration used. A parameter-preserving
first-order transfer returns the whole family of collapse probes;
in particular the arbitrary ground itself need not have generics.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate Issue30ProbeFamily / issue30ProbeFamily_m (δ w R A) in M using Z, Z.1, I :=
  ⟪∀ k ∈ δ, ∃ κ, (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) ∧ k ∈ κ ∧
    ∃ B D, fseq_space_sat_l(w,κ,B) ∧ cond_order_sat_l(B,D,B) ∧
      (∀ p q, entry_sat_l(p,q,D) ↔ p ∈ B ∧ q ∈ B ∧ q ⊆ p) ∧
      ∃ H Y F T S, groundPair_sat_l(w,R,A,H,Y,F,T,S) ∧
        cr_force_cover_sat_l(B,D,w,Y,F,T,S)⟫

private def issue30TestRow (n : Nat) : Fin (n+2) → Term (n+4) :=
  Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound ⟨i.val+4,by omega⟩))

private def issue30SetRow (n : Nat) : Fin (n+2) → Term (n+4) :=
  Fin.cases (.bound 1) (Fin.cases (.bound 3) (fun i => .bound ⟨i.val+4,by omega⟩))

def Issue30Tests {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  Formula.satisfies ((a.push w).push δ) (issue30Stable_m φ) ∧
  Formula.satisfies ((a.push w).push δ) (issue30Tower_m φ)

theorem issue30_tests_countable {n : Nat} (φ : UnarySchema n) (a : Env M n)
    {w δ R : M.Domain} (space : Baire_d I w R) (wd : Woodin_d I δ)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Issue30Tests φ a w δ ↔ Issue30TwoStep C φ a w δ ∧ Issue30TowerTest C φ a w δ :=
  and_congr (issue30Stable_sat_l C φ a w δ count) (issue30Tower_sat_l C space wd φ a count)

set_option maxHeartbeats 1600000 in
theorem issue30_probes_internal {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ R A : M.Domain} (space : Baire_d I w R) (wd : Woodin_d I δ)
    (ex : Issue30Exact φ a w A) (tests : Issue30Tests φ a w δ) :
    Issue30CollapsePairs C δ w R A := by
  let ρ := (((a.push A).push R).push w).push δ
  obtain ⟨N,_,th,η,transfer,f,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  let CN := (th ZFC).mpr C
  let ZN := ZFC.models_zf_l CN
  let IN := kp_pair_l (ZF.modelsKP ZN)
  let b : Env N n := ⟨fun i => η.bound ⟨i.val+4,by omega⟩,η.free⟩
  have tr (ψ : Formula 1 (n+2)) (hψ : ψ.FreeClosed) :
      Formula.satisfies ((a.push w).push δ) ψ ↔
        Formula.satisfies ((b.push (η.bound 1)).push (η.bound 0)) ψ := by
    have closed : ∀ i, (issue30TestRow n i).freeSupport = [] :=
      Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
    have h := transfer (ψ.bind (issue30TestRow n))
      ((Definitional.Formula.freeClosed_bind_iff_of_closed _ closed _).mpr hψ)
    rw [Formula.satisfies_bind, Formula.satisfies_bind] at h
    exact (Formula.closed_env_l _ hψ (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))).trans
      (h.trans (Formula.closed_env_l _ hψ (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  have en : Issue30Exact φ b (η.bound 1) (η.bound 3) := by
    have closed : ∀ i, (issue30SetRow n i).freeSupport = [] :=
      Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
    have h := transfer ((issue30Exact_m φ).bind (issue30SetRow n))
      ((Definitional.Formula.freeClosed_bind_iff_of_closed _ closed _).mpr (issue30Exact_closed φ))
    rw [Formula.satisfies_bind, Formula.satisfies_bind] at h
    refine (issue30Exact_sat_l ZN φ b _ _).mp ?_
    apply (Formula.closed_env_l _ (issue30Exact_closed φ) _).mp
    · apply h.mp
      exact (Formula.closed_env_l _ (issue30Exact_closed φ)
        (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))).mp
        ((issue30Exact_sat_l Z φ a w A).mpr ex)
    · exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have wn : Woodin_d IN (η.bound 0) :=
    (woodin_sat_l IN ZN.1 η .newest).mp
      ((transfer _ (woodin_closed_l .newest rfl)).mp ((woodin_sat_l I Z.1 ρ .newest).mpr wd))
  have sn : Baire_d IN (η.bound 1) (η.bound 2) :=
    (baire_sat_l IN ZN.1 η (.bound 1) (.bound 2)).mp
      ((transfer _ (baire_free_l (.bound 1) (.bound 2) rfl rfl)).mp ((baire_sat_l I Z.1 ρ (.bound 1) (.bound 2)).mpr space))
  have count := Exists.intro f onto
  obtain ⟨agree,tower⟩ := (issue30_tests_countable CN φ b sn wn ⟨f,onto⟩).mp
    ⟨(tr _ (issue30Stable_closed φ)).mp tests.1,(tr _ (issue30Tower_closed φ)).mp tests.2⟩
  have localN := issue30_probes_at_woodin CN count sn wn
    (fun x fx => (en x).trans (and_iff_right fx)) agree tower
  apply (issue30ProbeFamily_sat_l C ρ .newest (.bound 1) (.bound 2) (.bound 3)).mp
  apply (transfer _ (issue30ProbeFamily_m_freeClosed _ _ _ _ rfl rfl rfl rfl)).mpr
  exact (issue30ProbeFamily_sat_l CN η .newest (.bound 1) (.bound 2) (.bound 3)).mpr localN

/-- One Woodin and the two internal tests produce one pair with
all smaller forcing tests. The answer set itself is chosen here. -/
theorem issue30_internal_woodin {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ R : M.Domain} (space : Baire_d I w R) (wd : Woodin_d I δ)
    (tests : Issue30Tests φ a w δ) :
    ∃ A Ω Q K V W, Issue30Exact φ a w A ∧ M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  obtain ⟨A,ex⟩ := issue30_exact_set C space φ a
  have probes := issue30_probes_internal C space wd ex tests
  obtain ⟨w',_,hw',above,reg,_,_,_⟩ := wd
  obtain rfl := hw'.eq_l Z.1 space.1
  obtain ⟨Ω,Q,K,V,W,ord,pair,comp⟩ := issue30_pair_of_collapse C reg.isCardinal.1 above probes
  exact ⟨A,Ω,Q,K,V,W,ex,ord,pair,comp⟩

/-- A common pair at the limit. Both the set and the alphabet are
obtained in M; the tested Woodin may depend on the requested size. -/
theorem issue30_internal_limit {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w Λ R : M.Domain} (space : Baire_d I w R) (ord : M.IsOrdinal Λ) (wl : M.mem w Λ)
    (cofinal : ∀ k, M.mem k Λ → ∃ δ, M.mem k δ ∧ M.mem δ Λ ∧ Woodin_d I δ ∧
      Issue30Tests φ a w δ) :
    ∃ A Ω Q K V W, Issue30Exact φ a w A ∧ M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P Λ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  obtain ⟨A,ex⟩ := issue30_exact_set C space φ a
  have probes : Issue30CollapsePairs C Λ w R A := by
    intro k hk
    obtain ⟨δ,kd,_,wd,tests⟩ := cofinal k hk
    exact issue30_probes_internal C space wd ex tests k kd
  obtain ⟨Ω,Q,K,V,W,o,pair,comp⟩ := issue30_pair_of_collapse C ord wl probes
  exact ⟨A,Ω,Q,K,V,W,ex,o,pair,comp⟩

#print axioms issue30_internal_woodin
#print axioms issue30_internal_limit
#print axioms issue30_tests_countable
#print axioms issue30_probes_internal
end UltimateL.Intro.WeakCollapse
