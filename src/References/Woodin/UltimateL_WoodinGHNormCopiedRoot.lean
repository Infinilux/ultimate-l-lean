import UltimateL_WoodinGHNormRootMatrix
import UltimateL_WoodinGHNormEarlierPowerRow

/-! Transport the *given* native root tape to the true same-index
microstep in the strict earlier Jensen successor. The transitive object
being tested is the microstep, not the whole earlier universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
set_option maxHeartbeats 1950000
noncomputable def ghNormTraceRoot : Formula 1 3 := ghNormRootMatrix_m (.bound 0) (.bound 1) (.bound 2)
theorem gh_norm_trace_root_closed : ghNormTraceRoot.FreeClosed :=
 ghNormRootMatrix_m_freeClosed _ _ _ rfl rfl rfl
noncomputable def ghNormTraceTrans : Formula 1 1 := Formula.isTransitive .newest
theorem gh_norm_trace_trans_closed : ghNormTraceTrans.FreeClosed := Formula.isTransitive_freeClosed _ rfl
noncomputable def ghNormTraceQueries : Lr_family :=
 ghPureQueries ghNormTraceTrans gh_norm_trace_trans_closed ++ ghPureQueries ghNormTraceRoot gh_norm_trace_root_closed

theorem GhNormProperMicro.move_root {w R S α V U i X A H G C F γ V' U' X' t L t' L' : M.Domain}
    {extra : List M.Domain} {Φ : Lr_family}
    (m : GhNormProperMicro Z w R S α V U i X extra Φ A H G C F γ V' U' X')
    (hw : M.IsOmega w) (queries : ∀ q∈ghNormTraceQueries,q∈Φ)
    (tt : Rd_entry_d t t' F) (ll : Rd_entry_d L L' F) (root : GhRootTape Z X w t L) :
    GhRootTape Z X' w t' L' := by
  obtain ⟨_,_,_,tower,edge⟩ := m.micro
  have tx' := (tower.inside i X' edge).2
  have transRead (z : M.Domain) : Formula.satisfies ⟨fun _ : Fin 1=>z,fun _=>S⟩ ghNormTraceTrans ↔ M.TransitiveSet z :=
    Formula.satisfies_isTransitive_iff _ _
  have tx := (transRead X).mp ((m.fragment.transfer Z m.transitive m.collapse ghNormTraceTrans
    gh_norm_trace_trans_closed (Formula.isTransitive_delta0 _) (fun q h=>queries q (List.mem_append_left _ h))
    (fun _=>X) (fun _=>X') (fun _=>m.micro_image)).mpr ((transRead X').mpr tx'))
  have read (v : Fin 3→M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormTraceRoot ↔
      GhNormRootMatrix Z (v 0) (v 1) (v 2) := by
    unfold ghNormTraceRoot
    exact ghNormRootMatrix_sat_l Z _ _ _ _
  let a := fun j : Fin 3=>[X,t,L].get j
  let b := fun j : Fin 3=>[X',t',L'].get j
  have law := m.fragment.transfer Z m.transitive m.collapse ghNormTraceRoot gh_norm_trace_root_closed
    (gh_norm_root_matrix_delta ..) (fun q h=>queries q (List.mem_append_right _ h)) a b
    (Fin.cases m.micro_image (Fin.cases tt (Fin.cases ll (fun j=>j.elim0))))
  exact (gh_norm_root_matrix_read Z hw tx').mp <| (read b).mp <| law.mp <| (read a).mpr
    ((gh_norm_root_matrix_read Z hw tx).mpr root)

#print axioms GhNormProperMicro.move_root
end UltimateL.Intro.RankMarker
