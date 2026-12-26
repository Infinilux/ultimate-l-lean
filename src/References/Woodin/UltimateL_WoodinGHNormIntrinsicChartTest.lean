import UltimateL_WoodinGHNormIntrinsicSelected
import UltimateL_WoodinGHPinnedRealRows
import UltimateL_WoodinGHRealGraphMatrix
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def ghNormLiteralPair4 : Rt_form_m 4 :=
  kc_rt_rename_m ghTablePair (fun i=>[1,2,2,3,0].get i)

/-- The slots are f,g; the raw oracle is the untagged diagram. The
literal (u,f) itself must certify a counted chart for u. Merely
requiring some name to denote u would not enforce the required anchors. -/
noncomputable def ghNormRawChartTest : Rt_form_m 2 :=
  .conj gh_real_no_chain_t (.conj ghCongrReal_t (.forallR (.forallR
    (.neg (.conj ghNormLiteralPair4 (.neg gh_row_real_t))))))

private theorem gh_norm_raw_chart_sem {w R f g L Q : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (lr : M.MemberSubset L R)
    (rd : ∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c L) :
    Rt_truth_d L R ghNormRawChartTest (fun i=>[f,g].get i) ↔
      GhNoRealChain (M:=M) w f g R Q ∧
      (∀ a b, M.mem a R → M.mem b R → GhPredEq R Q a b → ∀ u, M.mem u R →
        Rd_entry_d a u Q → Rd_entry_d b u Q) ∧
      ∀ y, M.mem y R → ∀ a, M.mem a R → GhCodePair w f g y f a → GhRealRow Z w R Q a y := by
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let v : Fin 2 → M.Domain := fun i=>[f,g].get i
  have pair a y (ar : M.mem a R) (yr : M.mem y R) :
      Rt_truth_d L R ghNormLiteralPair4 (Fin.cases a (Fin.cases y v)) ↔ GhCodePair w f g y f a := by
    let t : Fin 5 → Fin 4 := fun i=>[1,2,2,3,0].get i
    have eq : (Fin.cases a (Fin.cases y v) : Fin 4 → M.Domain) ∘ t = fun i=>[y,f,f,g,a].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))))
    exact (kc_rt_rename_truth_l ghTablePair t L R _).trans
      ((Iff.of_eq (congrArg (Rt_truth_d L R ghTablePair) eq)).trans (gh_table_pair Z real idx yr fr ar))
  have row a y (ar : M.mem a R) (yr : M.mem y R) :
      Rt_truth_d L R gh_row_real_t (Fin.cases a (Fin.cases y v)) ↔ GhRealRow Z w R Q a y := by
    have eq : (Fin.cases a (Fin.cases y v) : Fin 4 → M.Domain) = fun i=>[a,y,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
    exact (Iff.of_eq (congrArg (Rt_truth_d L R gh_row_real_t) eq)).trans
      ((gh_four_real_truth_dc Z real dc idx lr ar yr gh_row_hc_t).trans (gh_row_hc_truth Z real idx ar yr rd))
  refine and_congr (gh_real_no_chain_truth Z real idx lr rd) (and_congr
    (gh_congr_real_truth Z real idx lr rd ⟨f,fr⟩) ?_)
  constructor
  · intro a y yr v vr p
    exact (row v y vr yr).mp (Classical.byContradiction fun no => a y yr v vr ⟨(pair v y vr yr).mpr p,no⟩)
  · intro a y yr v vr h
    exact h.2 ((row v y vr yr).mpr (a y yr v vr ((pair v y vr yr).mp h.1)))

/-- Real-syntax characterization of genuine transitive real-named
collapse with exact atomic edges and literal names (for the raw lane).
No transitive carrier, quotient, choice of names or oracle besides L is
supplied to the template. -/
theorem gh_norm_raw_chart_test_exact {w R f g L : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (lr : M.MemberSubset L R) :
    Rt_truth_d L R ghNormRawChartTest (fun i=>[f,g].get i) ↔
      ∃ T G, GhNormChartBase (M:=M) w R f g T L G := by
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  constructor
  · intro hit
    obtain ⟨Q,_,rd⟩ := hc_name_edges Z (R:=R) (ω:=w) (f:=f) (g:=g) (E:=L)
    obtain ⟨no,cg,lit⟩ := (gh_norm_raw_chart_sem Z real dc idx lr rd).mp hit
    obtain ⟨T,G,wc⟩ := wc_map_exists_l Z (gh_wf_of_no_real_chain_dc Z real dc idx no)
    refine ⟨T,G,lr,wc.transitive,Q,wc,rd,fun _ _ _ _ => wc.member_l Z cg,?_⟩
    intro y yr a pa
    exact gh_real_row_value Z wc cg (lit y yr a ((real.2 a).mpr (fn0_function_l K pa.1)) pa)
  · rintro ⟨T,G,_,_,Q,wc,rd,ed,anc⟩
    have all : M.MemberSubset R T := by
      intro y yr
      obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 y).mp yr)) idx.fst
      exact (wc.function.bound_l (anc y yr a pa)).2
    apply (gh_norm_raw_chart_sem Z real dc idx lr rd).mpr
    refine ⟨gh_no_real_chain Z real idx (wc.well_founded_l K),gh_forward_congr Z wc ed,?_⟩
    intro y yr a _ pa
    exact (gh_real_row_iff_value Z real (gh_choice_of_dc Z real.1 ⟨f,fr⟩ dc) all wc ed yr).mpr (anc y yr a pa)

#print axioms gh_norm_raw_chart_test_exact
end UltimateL.Intro.RankMarker