import UltimateL_WoodinGHPresentedPairLayer
import UltimateL_WoodinGHNativePresentedCarrier
/-! Bounded satisfaction of the original YesMetaZFC language on any exact
fully named transitive carrier, relative to its presented edge relation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ P F T : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 2200000 in
theorem gh_exact_diagram_delta {rel : M.Domain → M.Domain → Prop}
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (rel a b ↔ M.mem z y))
    (ep : GhBinaryTest Z w R θ rel)
    (decode : M.Domain → M.Domain) (read : ∀ a, M.mem a R → Rd_entry_d a (decode a) F)
    {n} {φ : Formula 1 n} (d : φ.IsDelta0) (cl : φ.FreeClosed)
    (v : M.Domain → Fin n → M.Domain) (names : GhVariables (M:=M) w v)
    (ρ : M.Domain → Env M n) (vals : ∀ x, Fn0_d w w x → ∀ i, (ρ x).bound i = decode (v x i)) :
    GhPointclass Z w R θ (fun x => Formula.satisfies (ρ x) φ) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have dr a (ar : M.mem a R) : M.mem (decode a) T := (wf.function.bound_l (read a ar)).2
  have onto y (yt : M.mem y T) : ∃ b, M.mem b R ∧ decode b=y := by
    obtain ⟨b,br,by'⟩ := wf.onto y yt
    exact ⟨b,br,(fn0_function_l K wf.function).1.2 b _ y (read b br) by'⟩
  have extn {m} {v : M.Domain → Fin m → M.Domain} (nv : GhVariables (M:=M) w v) :
      ∀ i x, Fn0_d w w x → M.mem (v x i) R :=
    fun i x xf => (real.2 _).mpr (fn0_function_l K ((nv i).2.2 x xf))
  induction d with
  | falsum =>
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th top)
    intro x _; simp [Formula.satisfies_falsum_iff]
  | truth => exact gh_pc_congr Z top (fun _ _ => (Formula.satisfies_truth_iff _).symm)
  | mem a b =>
    obtain ⟨i,rfl⟩ := rt_term_l a cl.1
    obtain ⟨j,rfl⟩ := rt_term_l b cl.2
    apply gh_pc_congr Z (ep (names i) (names j))
    intro x xf
    simp only [Formula.satisfies_mem_iff, Term.eval_bound, vals x xf]
    exact edge _ _ _ _ (read _ (extn names i x xf)) (read _ (extn names j x xf))
  | atom s hs args =>
    obtain ⟨i,hi⟩ := rt_term_l (args.get 0) (cl 0)
    obtain ⟨j,hj⟩ := rt_term_l (args.get 1) (cl 1)
    have ie := ep co.2.1 (gh_real_comp Z real (names i) co.1)
    have je := ep co.2.1 (gh_real_comp Z real (names j) co.1)
    cases s with
    | subset =>
      apply gh_pc_congr Z (gh_pc_all Z real ad dc th co (body:=fun x b => rel b (v x i) → rel b (v x j))
        (gh_pc_imp Z real ad dc th ie je))
      intro x xf
      simp only [Formula.satisfies_atom_subset_iff, hi, hj, Term.eval_bound, vals x xf]
      have iri := extn names i x xf
      have irj := extn names j x xf
      constructor
      · intro h y yi
        obtain ⟨b,br,rfl⟩ := onto y (wf.transitive _ (dr _ iri) y yi)
        exact (edge _ _ _ _ (read b br) (read _ irj)).mp (h b br ((edge _ _ _ _ (read b br) (read _ iri)).mpr yi))
      · intro h b br bi
        exact (edge _ _ _ _ (read b br) (read _ irj)).mpr (h _ ((edge _ _ _ _ (read b br) (read _ iri)).mp bi))
    | extensionalEq =>
      have eqp : GhBinaryTest Z w R θ (GhAdjEq (M:=M) R rel) := @gh_adj_eq_pointclass _ Z w R θ real ad dc th _ @ep
      apply gh_pc_congr Z (eqp (names i) (names j))
      intro x xf
      simp only [Formula.satisfies_atom_extensionalEq_iff, hi, hj, Term.eval_bound, vals x xf]
      refine (gh_adj_eq_value Z wf edge (read _ (extn names i x xf)) (read _ (extn names j x xf))).trans ?_
      exact ⟨fun e => e ▸ fun _ => Iff.rfl,Z.1.eq_of_same_members _ _⟩
  | neg _ ih => exact gh_pc_congr Z (gh_pc_not Z real ad dc th (ih cl v names ρ vals)) (fun _ _ => (Formula.satisfies_neg_iff ..).symm)
  | conj _ _ ih jh => exact gh_pc_congr Z (gh_pc_and Z real ad dc th (ih cl.1 v names ρ vals) (jh cl.2 v names ρ vals)) (fun _ _ => (Formula.satisfies_conj_iff ..).symm)
  | disj _ _ ih jh => exact gh_pc_congr Z (gh_pc_or Z real ad dc th (ih cl.1 v names ρ vals) (jh cl.2 v names ρ vals)) (fun _ _ => (Formula.satisfies_disj_iff ..).symm)
  | imp _ _ ih jh => exact gh_pc_congr Z (gh_pc_imp Z real ad dc th (ih cl.1 v names ρ vals) (jh cl.2 v names ρ vals)) (fun _ _ => (Formula.satisfies_imp_iff ..).symm)
  | iff _ _ ih jh => exact gh_pc_congr Z (gh_pc_iff Z real ad dc th (ih cl.1 v names ρ vals) (jh cl.2 v names ρ vals)) (fun _ _ => (Formula.satisfies_iff_iff ..).symm)
  | @forallMem m a ψ _ ih =>
    obtain ⟨ac,bc⟩ := (Formula.forallMem_freeClosed a ψ).mp cl
    obtain ⟨j,rfl⟩ := rt_term_l a ac
    have nv := gh_variables_push Z real co names
    let ρ' := fun z => (ρ (l z)).push (decode (r z))
    have vs z (zf : Fn0_d w w z) (i : Fin (m+1)) :
        (ρ' z).bound i = decode (Fin.cases (r z) (v (l z)) i) := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact vals (l z) (co.1.2.2 z zf) i
    have qb := ih bc _ nv ρ' vs
    apply gh_pc_congr Z (gh_pc_all Z real ad dc th co (body := fun x b =>
      rel b (v x j) → Formula.satisfies ((ρ x).push (decode b)) ψ)
      (gh_pc_imp Z real ad dc th (ep co.2.1 (gh_real_comp Z real (names j) co.1)) qb))
    intro x xf
    have irj := extn names j x xf
    simp only [Formula.satisfies_forallMem_iff, Term.eval_bound, vals x xf]
    constructor
    · intro h y yj
      obtain ⟨b,br,rfl⟩ := onto y (wf.transitive _ (dr _ irj) y yj)
      exact h b br ((edge _ _ _ _ (read b br) (read _ irj)).mpr yj)
    · intro h b br bj
      exact h (decode b) ((edge _ _ _ _ (read b br) (read _ irj)).mp bj)
  | @existsMem m a ψ _ ih =>
    obtain ⟨ac,bc⟩ := (Formula.existsMem_freeClosed a ψ).mp cl
    obtain ⟨j,rfl⟩ := rt_term_l a ac
    have nv := gh_variables_push Z real co names
    let ρ' := fun z => (ρ (l z)).push (decode (r z))
    have vs z (zf : Fn0_d w w z) (i : Fin (m+1)) :
        (ρ' z).bound i = decode (Fin.cases (r z) (v (l z)) i) := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact vals (l z) (co.1.2.2 z zf) i
    have qb := ih bc _ nv ρ' vs
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun x b =>
      rel b (v x j) ∧ Formula.satisfies ((ρ x).push (decode b)) ψ)
      (gh_pc_and Z real ad dc th (ep co.2.1 (gh_real_comp Z real (names j) co.1)) qb))
    intro x xf
    have irj := extn names j x xf
    simp only [Formula.satisfies_existsMem_iff, Term.eval_bound, vals x xf]
    constructor
    · rintro ⟨b,br,bj,p⟩
      exact ⟨decode b,(edge _ _ _ _ (read b br) (read _ irj)).mp bj,p⟩
    · rintro ⟨y,yj,p⟩
      obtain ⟨b,br,rfl⟩ := onto y (wf.transitive _ (dr _ irj) y yj)
      exact ⟨b,br,(edge _ _ _ _ (read b br) (read _ irj)).mpr yj,p⟩
#print axioms gh_exact_diagram_delta
end UltimateL.Intro.RankMarker
