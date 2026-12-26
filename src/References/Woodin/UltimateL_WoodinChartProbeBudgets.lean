import UltimateL_WoodinRealizedProbeBudget

/-! # The probe map is the restriction of the actual old-sign chart
Do not select two realizations of the fine seed.  Work with the very
chart used to compare signs on cofinal stages; its actual restriction
to j(T) already covers every copied size budget and every name in T. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M : Structure.{u}} {N : Structure.{u}} (C : M.Models ZFC) (CN : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

/-- Coverage for a specified chart, with no existential choice of
realization left between the signed-name test and the residual probe. -/
theorem chart_restriction_realizes_probe_budgets
    {δ θ T V X : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s) (cut : CutCopy M N T j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I θ T) (lim : M.IsLimitOrdinal θ)
    (crit : V_d I δ V) (vt : M.mem V T)
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tj : N.mem (j T) (j X))
    (wX : N.mem W (j X)) (nT : Nonempty {x // N.mem x (j T)}) (nX : Nonempty {x // N.mem x (j X)})
    (real : FullMap (rt_model_l (j X) nX) M)
    (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x) :
    let A := rt_model_l (j T) nT
    let a := (actual_image_rank_inclusion nT nX tj tt tr).composed real
    (∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x) ∧
      ∀ μ, M.mem μ T → ∃ b : A.Domain, b.val = c μ ∧ a.map b = μ ∧
        SetCoveredStage a b ∧ (M.IsOrdinal μ → N.mem b.val (j δ)) := by
  intro A a
  have jv := Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) crit
  have vj : N.mem (j V) (j T) := (Elementary.mem seed.el V T).mpr vt
  let K := rt_model_l (j X) nX
  let inc : FullMap A K := actual_image_rank_inclusion nT nX tj tt tr
  let B : K.Domain := ⟨j T,tj⟩
  have rng (y : K.Domain) : K.mem y B ↔ ∃ x : A.Domain, inc.map x = y :=
    actual_image_rank_range nT nX tj tt tr y
  have range (y : M.Domain) : M.mem y (real.map B) ↔ ∃ x : A.Domain, a.map x = y := by
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := (real.full B y).mp hy
      obtain ⟨x,rfl⟩ := (rng z).mp hz
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact real.mem.mpr ((rng (inc.map x)).mpr ⟨x,rfl⟩)
  have into (x : M.Domain) (xt : M.mem x T) : N.mem (c x) (j T) :=
    tt _ vj _ (copied_packet_below_moved_rank C seed cut sc rank lim jv xt)
  let cp (x : M.Domain) (xt : M.mem x T) : A.Domain := ⟨c x,into x xt⟩
  have fix (x : M.Domain) (xt : M.mem x T) : a.map (cp x xt) = x := fixed x xt
  refine ⟨fun x xt => ⟨cp x xt,rfl,fix x xt⟩,?_⟩
  intro μ μT
  refine ⟨cp μ μT,rfl,fix μ μT,⟨⟨real.map B,range⟩,?_⟩,fun oμ => cut.bound seed sc rank μT oμ⟩
  intro y sub
  have yT := v_subset_mem_l I rank μT (show M.MemberSubset y μ from (fix μ μT) ▸ sub)
  exact ⟨cp y yT,fix y yT⟩

#print axioms chart_restriction_realizes_probe_budgets
end UltimateL.Intro.WeakCollapse
