import UltimateL_WoodinGHRealFormulaEdges

/-! The raw graph's wellfoundedness test is one real formula. Numeric
coordinates of the packed real are read over the graph of f, not as
additional free parameters or illicit real quantifiers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def gh_packed_digits_m {n} (f g c i a : Term n) : Formula 1 n :=
  kc_all_m f (kc_all_m f.weaken
    (.iff (rd_entry0_m (.bound 1) .newest a.weaken.weaken)
      (kc_some_m f.weaken.weaken
      (.conj (rd_entry0_m .newest i.weaken.weaken.weaken f.weaken.weaken.weaken)
        (.conj (rd_entry0_m .newest (.bound 2) g.weaken.weaken.weaken)
          (rd_entry0_m .newest (.bound 1) c.weaken.weaken.weaken))))))

private theorem gh_packed_digits_delta {n} (f g c i a : Term n) :
    (gh_packed_digits_m f g c i a).IsDelta0 :=
  kc_all_delta_l (kc_all_delta_l (.iff (rd_entry0_delta_l ..) (kc_some_delta_l
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

private theorem gh_packed_digits_closed {n} (f g c i a : Term n)
    (hf : f.freeSupport = []) (hg : g.freeSupport = []) (hc : c.freeSupport = [])
    (hi : i.freeSupport = []) (ha : a.freeSupport = []) :
    (gh_packed_digits_m f g c i a).FreeClosed :=
  kc_all_closed_l _ _ hf (kc_all_closed_l _ _ (by simpa using hf)
    ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using ha),
      kc_some_closed_l _ _ (by simpa using hf)
        ⟨rd_entry0_m_freeClosed _ _ _ rfl (by simpa using hi) (by simpa using hf),
          rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using hg),
          rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using hc)⟩⟩)

include Z in
private theorem gh_packed_digits_truth {n} (ρ : Env M n) (f g c i a : Term n) {ω}
    (ff : Fn0_d ω ω (f.eval ρ)) (af : Fn0_d ω ω (a.eval ρ)) :
    Formula.satisfies ρ (gh_packed_digits_m f g c i a) ↔
      GhPackedRow ω (f.eval ρ) (g.eval ρ) (c.eval ρ) (i.eval ρ) (a.eval ρ) := by
  have h1 (x : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push x)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have h2 (x y : M.Domain) : Fn0_d ω ω (f.weaken.weaken.eval ((ρ.push x).push y)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [gh_packed_digits_m,kc_all_sat_l _ _ _ ff,kc_all_sat_l _ _ _ (h1 _),
    kc_some_sat_l _ _ _ (h2 _ _),Formula.satisfies_iff_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l Z.1,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨af,h⟩,And.right⟩

-- Slots are b,a,c,f,g. The two successors are the only quantified integers.
private noncomputable def gh_adjacent_m : Formula 1 5 :=
  kc_some_m (.bound 3) (kc_some_m (.bound 4)
    (.conj (KP.succ0_m .newest (.bound 1))
      (.conj (gh_packed_digits_m (.bound 5) (.bound 6) (.bound 4) (.bound 1) (.bound 3))
        (gh_packed_digits_m (.bound 5) (.bound 6) (.bound 4) .newest (.bound 2)))))

private theorem gh_adjacent_closed : gh_adjacent_m.FreeClosed := by
  unfold gh_adjacent_m
  refine kc_some_closed_l _ _ rfl (kc_some_closed_l _ _ rfl
    ⟨?_,gh_packed_digits_closed _ _ _ _ _ rfl rfl rfl rfl rfl,
      gh_packed_digits_closed _ _ _ _ _ rfl rfl rfl rfl rfl⟩)
  simp -implicitDefEqProofs [KP.succ0_m,Definitional.Formula.FreeClosed]

private theorem gh_adjacent_delta : gh_adjacent_m.IsDelta0 :=
  kc_some_delta_l (kc_some_delta_l (.conj (KP.succ0_delta_l ..)
    (.conj (gh_packed_digits_delta ..) (gh_packed_digits_delta ..))))

include Z in
private theorem gh_adjacent_truth {ω f g c a b : M.Domain} (base : M.Domain)
    (ff : Fn0_d ω ω f) (af : Fn0_d ω ω a) (bf : Fn0_d ω ω b) :
    Formula.satisfies (⟨fun k => [b,a,c,f,g].get k,fun _ => base⟩ : Env M 5) gh_adjacent_m ↔
      ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.SuccessorOf j i ∧
        GhPackedRow ω f g c i a ∧ GhPackedRow ω f g c j b := by
  let ρ : Env M 5 := ⟨fun k => [b,a,c,f,g].get k,fun _ => base⟩
  have h0 : Fn0_d ω ω ((.bound 3 : Term 5).eval ρ) := ff
  have h1 (i : M.Domain) : Fn0_d ω ω ((.bound 4 : Term 6).eval (ρ.push i)) := ff
  have rr (i j : M.Domain) := gh_packed_digits_truth Z ((ρ.push i).push j)
    (.bound 5) (.bound 6) (.bound 4) (.bound 1) (.bound 3) ff af
  have ss (i j : M.Domain) := gh_packed_digits_truth Z ((ρ.push i).push j)
    (.bound 5) (.bound 6) (.bound 4) .newest (.bound 2) ff bf
  change Formula.satisfies ρ gh_adjacent_m ↔ _
  simp only [gh_adjacent_m,kc_some_sat_l _ _ _ h0,kc_some_sat_l _ _ _ (h1 _),
    Formula.satisfies_conj_iff,KP.succ0_sat_l Z.1,rr,ss]
  rfl

private noncomputable def gh_chain_shape (adj ed : Rt_form_m 5) : Rt_form_m 2 :=
  .neg (.existsR (.forallR (.forallR (.neg (.conj adj (.neg ed))))))

private theorem gh_chain_read (E R : M.Domain) (adj ed : Rt_form_m 5) (v : Fin 2 → M.Domain) :
    Rt_truth_d E R (gh_chain_shape adj ed) v ↔
      ¬ ∃ c, M.mem c R ∧ ∀ a, M.mem a R → ∀ b, M.mem b R →
        ¬ (Rt_truth_d E R adj (Fin.cases b (Fin.cases a (Fin.cases c v))) ∧
          ¬ Rt_truth_d E R ed (Fin.cases b (Fin.cases a (Fin.cases c v)))) := Iff.rfl

/-- The only free slots are f,g; the predicate is E. -/
noncomputable def gh_real_no_chain_t : Rt_form_m 2 :=
  gh_chain_shape (.bounded gh_adjacent_m gh_adjacent_closed gh_adjacent_delta)
    (kc_rt_rename_m gh_real_edge_t (fun k => [0,1,3,4].get k))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
include Z in
theorem gh_real_no_chain_truth {ω R E P f g : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) :
    Rt_truth_d E R gh_real_no_chain_t (fun k => [f,g].get k) ↔ GhNoRealChain ω f g R P := by
  let v : Fin 2 → M.Domain := fun k => [f,g].get k
  let ξ (c a b : M.Domain) : Fin 5 → M.Domain := Fin.cases b (Fin.cases a (Fin.cases c v))
  let τ : Fin 4 → Fin 5 := fun k => [0,1,3,4].get k
  let ed := kc_rt_rename_m gh_real_edge_t τ
  have edge c a b (ar : M.mem a R) (br : M.mem b R) :
      Rt_truth_d E R ed (ξ c a b) ↔ Rd_entry_d b a P := by
    have eq : ξ c a b ∘ τ = fun k => [b,a,f,g].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    have hit := kc_rt_rename_truth_l gh_real_edge_t τ E R (ξ c a b)
    rw [eq] at hit
    exact hit.trans (gh_real_edge_exact Z real idx sub read br ar)
  have adj c a b (ar : M.mem a R) (br : M.mem b R) :
      Formula.satisfies (⟨ξ c a b,fun _ => E⟩ : Env M 5) gh_adjacent_m ↔
        ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.SuccessorOf j i ∧
          GhPackedRow ω f g c i a ∧ GhPackedRow ω f g c j b :=
    by
      have eq : ξ c a b = fun k : Fin 5 => [b,a,c,f,g].get k :=
        funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (fun i => i.elim0))))))
      rw [eq]
      exact gh_adjacent_truth (ω:=ω) (f:=f) (g:=g) (c:=c) (a:=a) (b:=b) Z E idx.fst
        (fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp ar))
        (fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br))
  let adjt : Rt_form_m 5 := .bounded gh_adjacent_m gh_adjacent_closed gh_adjacent_delta
  refine (gh_chain_read E R adjt ed v).trans ?_
  constructor
  · intro hv c cr bad
    apply hv
    refine ⟨c,cr,fun a ar b br ⟨next,ne⟩ => ?_⟩
    obtain ⟨i,iw,j,jw,s,ia,jb⟩ := (adj c a b ar br).mp next
    exact ne ((edge c a b ar br).mpr (bad i j a b iw jw ar br s ia jb))
  · rintro hv ⟨c,cr,bad⟩
    apply hv c cr
    intro i j a b iw jw ar br s ia jb
    apply Classical.byContradiction
    intro no
    exact bad a ar b br ⟨(adj c a b ar br).mpr ⟨i,iw,j,jw,s,ia,jb⟩,
      fun e => no ((edge c a b ar br).mp e)⟩

#print axioms gh_real_no_chain_truth
end UltimateL.Intro.RankMarker
