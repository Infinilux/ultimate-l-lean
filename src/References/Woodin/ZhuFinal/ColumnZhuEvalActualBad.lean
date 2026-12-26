import ColumnZhuEvalReflectedPair

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7000000

noncomputable def zhuBadMarked12 (φ : Formula 1 4) (hc : φ.FreeClosed) : Formula 1 12 :=
  zhu_bad_marked_shell_m φ hc (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest

theorem zhuBadMarked12_closed (φ : Formula 1 4) (hc : φ.FreeClosed) :
    (zhuBadMarked12 φ hc).FreeClosed := by
  unfold zhuBadMarked12
  exact zhu_bad_marked_shell_m_freeClosed φ hc _ _ _ _ _ _ _ _ _ _ _ _ hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def zhuBadQueries (φ : Formula 1 4) (hc : φ.FreeClosed) : List Lr_formula :=
  [⟨10,.existsE (.existsE (zhuBadMarked12 φ hc)),zhuBadMarked12_closed φ hc⟩,
   ⟨12,zhuBadMarked12 φ hc,zhuBadMarked12_closed φ hc⟩]

theorem zhuBadMarked12_read (φ : Formula 1 4) (hc : φ.FreeClosed)
    (ρ : Env M 10) (G x : M.Domain) :
    Formula.satisfies ((ρ.push G).push x) (zhuBadMarked12 φ hc) ↔
      ZhuBadMarkedShell Z φ hc (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
        (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) G x := by
  unfold zhuBadMarked12
  exact zhu_bad_marked_shell_sat_l Z φ hc ((ρ.push G).push x) ..

/-- Preserve the actual bad filter and named real, not just some
collapsed bad shell.  The two marked fields are selected by the
same actual cofinal tower evaluation using finite reflection only. -/
theorem zhu_eval_actual_bad {w η C A : M.Domain} {Φ : List Lr_formula}
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    (included : ∀q,q∈zhuBadQueries φ hc→q∈Φ)
    (ρ : Env M 10) (inE : ∀i,M.mem (ρ.bound i) S.E)
    (inV : ∀i,M.mem (ρ.bound i) S.rankCarrier)
    (bad : ZhuBadShell Z φ hc (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
        (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)) :
    ∃G x,M.mem G S.E∧M.mem x S.E∧
      ZhuBadMarkedShell Z φ hc (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
        (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) G x := by
  let ψ := zhuBadMarked12 φ hc
  have cl := zhuBadMarked12_closed φ hc
  have r0 : Lr_reflect_d (.existsE (.existsE ψ)) S.rankCarrier :=
    S.reflects ⟨10,.existsE (.existsE ψ),cl⟩ (included _ (by simp [zhuBadQueries,ψ]))
  have r1 : Lr_reflect_d ψ S.rankCarrier :=
    S.reflects ⟨12,ψ,cl⟩ (included _ (by simp [zhuBadQueries,ψ]))
  obtain ⟨G,x,hit⟩ := zhu_bad_marked_shell_exists Z hc bad
  obtain ⟨G',x',gE,xE,hit'⟩ := zhu_eval_reflected_pair CM S ψ cl r0 r1 ρ inE inV
    ⟨G,x,(zhuBadMarked12_read CM φ hc ρ G x).mpr hit⟩
  exact ⟨G',x',gE,xE,(zhuBadMarked12_read CM φ hc ρ G' x').mp hit'⟩

#print axioms zhu_eval_actual_bad
end UltimateL.RouteCol
