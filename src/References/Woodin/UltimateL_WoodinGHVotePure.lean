import UltimateL_WoodinGHDecoderTask

/-! Erase tests in a real formula which do not read its set-of-reals
predicate. These tests can have arbitrary alternating real quantifiers;
no assumption on their topological complexity is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ E P D G X U f I : M.Domain}

def ghReadsPredicate : {k : Nat} → Rt_form_m k → Bool
  | _, .falsum | _, .equal .. | _, .member .. | _, .bounded .. => false
  | _, .holds .. => true
  | _, .neg p | _, .existsR p | _, .forallR p => ghReadsPredicate p
  | _, .conj p q => ghReadsPredicate p || ghReadsPredicate q

theorem gh_unread_truth {k} (p : Rt_form_m k) (h : ghReadsPredicate p = false)
    (Y T R : M.Domain) (v : Fin k → M.Domain) :
    Rt_truth_d Y R p v ↔ Rt_truth_d T R p v := by
  induction p with
  | falsum | equal | member => exact Iff.rfl
  | holds => contradiction
  | bounded φ cl d => exact Formula.closed_env_l φ cl rfl
  | neg p ih => exact not_congr (ih h _)
  | conj p q ih jh =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp h
    exact and_congr (ih a _) (jh b _)
  | existsR p ih =>
    exact exists_congr fun x => and_congr_right fun _ => ih h (Fin.cases x v)
  | forallR p ih =>
    exact forall_congr' fun x => forall_congr' fun _ => ih h (Fin.cases x v)

theorem gh_unread_rename {k m} (p : Rt_form_m k) (u : Fin k → Fin m) :
    ghReadsPredicate (kc_rt_rename_m p u) = ghReadsPredicate p := by
  induction p generalizing m with
  | falsum | equal | member | holds | bounded => rfl
  | neg p ih => exact ih u
  | conj p q ih jh => exact (congrArg (fun a => a || _) (ih u)).trans (congrArg (fun b => _ || b) (jh u))
  | existsR p ih => exact ih _
  | forallR p ih => exact ih _

/-- This includes all four real-name pins in ghFourReal and the
internal validity guards inserted by the HC compiler. -/
theorem gh_guard_codes_unread :
    ghReadsPredicate kc_valid_t = false ∧ ghReadsPredicate gh_real_hc_root_t = false ∧
    ghReadsPredicate kc_eq_t = false ∧ ghReadsPredicate kc_mem_t = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def GhTrimmedFragment (I X U R G f : M.Domain) : GhQueryCondition M :=
  fun q v => ghReadsPredicate q = false ∨ GhFragmentedQuery (M := M) I X U R G f q v

theorem gh_ready_unread {k} (p : Rt_form_m k) (h : ghReadsPredicate p = false)
    (v : Fin k → M.Domain) :
    GhVoteReady (M := M) E R (GhTrimmedFragment I X U R G f) p v := by
  induction p with
  | falsum | equal | member | holds | bounded => trivial
  | neg p ih => exact ih h v
  | conj p q ih jh =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp h
    exact .inl ⟨ih a v,jh b v⟩
  | existsR p ih => exact .inr ⟨.inl h,fun x _ => ih h (Fin.cases x v)⟩
  | forallR p ih => exact .inr ⟨.inl h,fun x _ => ih h (Fin.cases x v)⟩

include Z in
/-- If an unread query has no answers before the vote then it has no
answers on any slice, so the mixed-answer obstruction cannot start. -/
theorem gh_branch_unread {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (u : Maximal_d (ℳ := M) X U) (h : ghReadsPredicate p = false) :
    GhBranchCheck (M := M) w X E U R G f p v := by
  intro no bad
  obtain ⟨W,A,read,au,hit,rest⟩ := bad
  obtain ⟨d,da⟩ := u.2.1 A au
  obtain ⟨x,dx⟩ := hit d da
  obtain ⟨_,xr,test⟩ := (read d x).mp dx
  obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
  exact no x xr ((gh_unread_truth p h Y E R (Fin.cases x v)).mp (test Y sl))

/-- As for the decoder's original fragment route, except that unread
subformulas never require an oscillation calculation. -/
theorem gh_decoder_of_trimmed_vote (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (idx : Fseq_space_d J w w I)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U f)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (v : Fin 3 → M.Domain)
    (vr : ∀ i, M.mem (v i) R) (yes : Rt_truth_d E R (ghTraceReal φ cl) v)
    (ready : GhVoteReady (M := M) E R (GhTrimmedFragment I X U R G f)
      (ghTraceReal φ cl) v) : GhDecoderWitness Z w R θ v := by
  obtain ⟨space,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,u,cc,_,map,red⟩ := vote
  have ok : GhVoteReady (M := M) E R (GhBranchCheck w X E U R G f) (ghTraceReal φ cl) v := by
    apply gh_ready_of_false_queries (a := GhTrimmedFragment I X U R G f) _ _ _ ready
    intro k q t _ h
    rcases h with pure | fragment
    · exact gh_branch_unread Z q t u pure
    exact fun _ => gh_unmixed_of_fragment Z real idx q t fragment
  obtain ⟨_,Y,_,_,pres,sol⟩ := gh_solution_of_one_vote Z real ad dc th space nw xs u cc map red cols
    (ghTraceReal φ cl) v vr yes ok
  exact ⟨φ,cl,Y,sol,pres⟩


/-- The actual final conjunct after the four name checks in the real
compiler. This extracts the existing expression rather than copying
the private HC compiler. -/
noncomputable def ghFourVoteCore (ψ : Kh_form_m 5) : Rt_form_m 8 :=
  match ghFourReal ψ with
  | .existsR (.existsR (.existsR (.existsR (.conj _ (.conj _ (.conj _ (.conj _ p))))))) => p
  | _ => .falsum

private noncomputable def ghVotePin (i j : Fin 8) : Rt_form_m 8 :=
  .conj (kc_rt_rename_m kc_valid_t (fun k => [6,7,i].get k))
    (kc_rt_rename_m gh_real_hc_root_t (fun k => [6,7,i,j].get k))

private theorem gh_vote_pin_pure (i j : Fin 8) : ghReadsPredicate (ghVotePin i j) = false := by
  change (ghReadsPredicate (kc_rt_rename_m kc_valid_t _) ||
    ghReadsPredicate (kc_rt_rename_m gh_real_hc_root_t _)) = false
  rw [gh_unread_rename, gh_unread_rename, gh_guard_codes_unread.1, gh_guard_codes_unread.2.1]
  rfl

/-- Pin all four names once, before varying the set being voted on.
The names need not be OD, and no ambient model of choice is used. -/
theorem gh_pin_before_vote {k : Nat} (ψ : Kh_form_m 5)
    (ρ : Fin 4 → Fin k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R (kc_rt_rename_m (ghFourReal ψ) ρ) v) :
    ∃ t : Fin 8 → M.Domain, (∀ i, M.mem (t i) R) ∧
       Rt_truth_d E R (ghFourVoteCore ψ) t ∧
       ∀ Y, Rt_truth_d Y R (ghFourVoteCore ψ) t →
         Rt_truth_d Y R (kc_rt_rename_m (ghFourReal ψ) ρ) v := by
  have h := (kc_rt_rename_truth_l (ghFourReal ψ) ρ E R v).mp yes
  simp only [ghFourReal,Rt_truth_d] at h
  obtain ⟨a,ar,b,br,c,cr,d,dr,pa,pb,pc,pd,h⟩ := h
  let t : Fin 8 → M.Domain := Fin.cases d (Fin.cases c (Fin.cases b (Fin.cases a (v ∘ ρ))))
  refine ⟨t,Fin.cases dr (Fin.cases cr (Fin.cases br (Fin.cases ar (fun i => vr (ρ i))))),h,?_⟩
  intro Y pass
  apply (kc_rt_rename_truth_l (ghFourReal ψ) ρ Y R v).mpr
  simp only [ghFourReal,Rt_truth_d]
  refine ⟨a,ar,b,br,c,cr,d,dr,?_,?_,?_,?_,pass⟩
  · exact (gh_unread_truth _ (gh_vote_pin_pure 3 4) E Y R t).mp pa
  · exact (gh_unread_truth _ (gh_vote_pin_pure 2 5) E Y R t).mp pb
  · exact (gh_unread_truth _ (gh_vote_pin_pure 1 6) E Y R t).mp pc
  · exact (gh_unread_truth _ (gh_vote_pin_pure 0 7) E Y R t).mp pd

noncomputable def ghDecoderVoteCore (φ : Formula 1 2) (cl : φ.FreeClosed) : Rt_form_m 8 :=
  ghFourVoteCore (kh_rename_m (ghTraceHC φ cl) (fun i => [1,2,3,4].get i))

/-- A core evaluation implies the entire original fixed-parameter decoder
for any replacement predicate, at the names chosen from the input.
This is a genuine restriction to one tuple, not a uniformity premise. -/
theorem gh_named_decoder_core (φ : Formula 1 2) (cl : φ.FreeClosed) (v : Fin 3 → M.Domain)
    (vr : ∀ i, M.mem (v i) R) (yes : Rt_truth_d E R (ghTraceReal φ cl) v) :
    ∃ t : Fin 8 → M.Domain, (∀ i, M.mem (t i) R) ∧
      Rt_truth_d E R (ghDecoderVoteCore φ cl) t ∧
      ∀ Y, Rt_truth_d Y R (ghDecoderVoteCore φ cl) t → Rt_truth_d Y R (ghTraceReal φ cl) v := by
  unfold ghTraceReal at *
  exact gh_pin_before_vote _ _ v vr yes

#print axioms gh_named_decoder_core
#print axioms gh_guard_codes_unread
#print axioms gh_ready_unread
#print axioms gh_decoder_of_trimmed_vote
end UltimateL.Intro.RankMarker
