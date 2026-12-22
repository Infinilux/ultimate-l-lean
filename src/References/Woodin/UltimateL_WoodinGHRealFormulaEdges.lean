import UltimateL_WoodinGHGraphTest

/-! The exact raw edge test, without an ordinal parameter.
The real f bounds all natural-number quantifiers through its own graph.
The witness for pairing two real names is a quantified real, not a
second predicate on reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def gh_pair_digits_m : Formula 1 5 :=
  kc_all_m (.bound 0) (kc_all_m (.bound 1) (kc_all_m (.bound 2) (kc_all_m (.bound 3)
  (.imp (rd_entry0_m (.bound 3) (.bound 2) (.bound 6))
    (.imp (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
      (.imp (rd_entry0_m (.bound 3) (.bound 0) (.bound 8))
        (.conj (rd_entry0_m (.bound 0) (.bound 2) (.bound 4))
          (rd_entry0_m (.bound 0) (.bound 1) (.bound 5)))))))))

private theorem gh_pair_digits_closed : gh_pair_digits_m.FreeClosed :=
  kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl
    (kc_all_closed_l _ _ rfl ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)))

private theorem gh_pair_digits_delta : gh_pair_digits_m.IsDelta0 :=
  kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

set_option maxHeartbeats 600000 in
include Z in
private theorem gh_pair_digits_truth {ω f g x y c : M.Domain} (ff : Fn0_d ω ω f)
    (cf : Fn0_d ω ω c) (z₀ : M.Domain) :
    Formula.satisfies (⟨fun j => [f,g,x,y,c].get j,fun _ => z₀⟩ : Env M 5) gh_pair_digits_m ↔
      GhCodePair ω f g x y c := by
  let ρ : Env M 5 := ⟨fun j => [f,g,x,y,c].get j,fun _ => z₀⟩
  have h0 : Fn0_d ω ω ((.bound 0 : Term 5).eval ρ) := ff
  have h1 (i : M.Domain) : Fn0_d ω ω ((.bound 1 : Term 6).eval (ρ.push i)) := ff
  have h2 (i a : M.Domain) : Fn0_d ω ω ((.bound 2 : Term 7).eval ((ρ.push i).push a)) := ff
  have h3 (i a b : M.Domain) : Fn0_d ω ω ((.bound 3 : Term 8).eval (((ρ.push i).push a).push b)) := ff
  change Formula.satisfies ρ gh_pair_digits_m ↔ _
  simp only [gh_pair_digits_m,kc_all_sat_l _ _ _ h0,kc_all_sat_l _ _ _ (h1 _),
    kc_all_sat_l _ _ _ (h2 _ _),kc_all_sat_l _ _ _ (h3 _ _ _),
    Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
  change (∀ i, M.mem i ω → ∀ a, M.mem a ω → ∀ b, M.mem b ω → ∀ z, M.mem z ω →
    Rd_entry_d i a x → Rd_entry_d i b y → Rd_entry_d i z c →
      Rd_entry_d z a f ∧ Rd_entry_d z b g) ↔ _
  exact ⟨fun h => ⟨cf,h⟩,And.right⟩

/-- The four free slots are x, y, f, g. No natural number, ordinal, or
transitive carrier is a free parameter of the real formula. -/
noncomputable def gh_real_edge_t : Rt_form_m 4 :=
  .existsR (.conj
    (kc_rt_rename_m (.bounded gh_pair_digits_m gh_pair_digits_closed gh_pair_digits_delta)
      (fun j => [3,4,1,2,0].get j))
    (.holds 0))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include Z in
theorem gh_real_edge_truth {ω R E f g x y : M.Domain} (real : Baire_d I ω R)
    (ff : Fn0_d ω ω f) (sub : M.MemberSubset E R) :
    Rt_truth_d E R gh_real_edge_t (fun j => [x,y,f,g].get j) ↔
      ∃ c, GhCodePair ω f g x y c ∧ M.mem c E := by
  let v : Fin 4 → M.Domain := fun j => [x,y,f,g].get j
  let τ : Fin 5 → Fin 5 := fun j => [3,4,1,2,0].get j
  let packet : Rt_form_m 5 := .bounded gh_pair_digits_m gh_pair_digits_closed gh_pair_digits_delta
  let predRead := kc_rt_rename_m packet τ
  have truth (c : M.Domain) (cr : M.mem c R) :
      Rt_truth_d E R predRead (Fin.cases c v) ↔ GhCodePair ω f g x y c := by
    have eq : (Fin.cases c v) ∘ τ = fun j => [f,g,x,y,c].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => j.elim0))))))
    have basic := kc_rt_rename_truth_l packet τ E R (Fin.cases c v)
    rw [eq] at basic
    exact basic.trans (gh_pair_digits_truth Z ff (fn0_of_function_l (ZF.modelsKP Z) ((real.2 c).mp cr)) E)
  change (∃ c, M.mem c R ∧ Rt_truth_d E R predRead (Fin.cases c v) ∧ M.mem c E) ↔ _
  exact ⟨fun ⟨c,cr,h,cE⟩ => ⟨c,(truth c cr).mp h,cE⟩,
    fun ⟨c,h,cE⟩ => ⟨c,sub c cE,(truth c (sub c cE)).mpr h,cE⟩⟩

include Z in
/-- Read the exact edge of an actual coded presentation from a single
set-of-reals predicate. -/
theorem gh_real_edge_exact {ω R E f g P x y : M.Domain} (real : Baire_d I ω R)
    (idx : Kc_index_d I ω f g) (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E)
    (xr : M.mem x R) (yr : M.mem y R) :
    Rt_truth_d E R gh_real_edge_t (fun j => [x,y,f,g].get j) ↔ Rd_entry_d x y P :=
  (gh_real_edge_truth Z real idx.fst sub).trans
    (⟨fun h => (read x y).mpr ⟨xr,yr,h⟩,fun h => ((read x y).mp h).2.2⟩)

#print axioms gh_real_edge_exact
end UltimateL.Intro.RankMarker
