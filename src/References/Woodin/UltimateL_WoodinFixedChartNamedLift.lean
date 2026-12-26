import UltimateL_WoodinNativePrefixComparison
import UltimateL_WoodinChartProbeBudgets

/-! # One old chart for both finite packets at an actual prefix
The auxiliary cardinal and its injection need not be fields supplied by
a probe. They can be built inside the inaccessible seed rank, above both
the probe's old ordinal and the critical point. The actual restriction of
the given sign chart then lifts to a map which both hits the selected
outer names and reads the elementary images of the original tree names.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M N : Structure.{u}} {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ θ T V w : M.Domain}

private theorem stronger_budget_below {α : M.Domain}
    (st : M.IsStrongLimitCardinal I θ) (atθ : M.mem α θ) :
    ∃ ν, M.mem ν θ ∧ M.IsCardinal I ν ∧ M.mem α ν := by
  obtain ⟨ν,h⟩ := ZF.exists_hartogsNumber Z I α
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z α
  obtain ⟨μ,mt,le⟩ := ZF.ordinal_small_bound_l I Z st.1.1 (st.2 α atθ B pow)
  have vt : M.mem ν θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.1 (st.1.1.mem mt) with e | lt | gt
    · exact e.symm ▸ mt
    · exact st.1.1.transitive μ mt ν lt
    · obtain ⟨m,mf⟩ := (h.2 μ (st.1.1.mem mt)).mp gt
      obtain ⟨b,bf⟩ := le
      exact ((ZF.cardinalLess_powerSet Z I pow).2 (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_singletonInjectionToPowerSet Z I pow) (ZF.exists_compositionInjection Z I bf mf))).elim
  exact ⟨ν,vt,h.isCardinal Z I,(h.2 α (st.1.1.mem atθ)).mpr (ZF.exists_inclusionInjection Z I (fun _ a => a))⟩

theorem native_probe_auxiliary_budget
    (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V) (rank : V_d I θ T)
    (strong : M.IsStrongLimitCardinal I θ) (lim : M.IsLimitOrdinal θ)
    (hw : M.IsOmega w) (wd : M.mem w δ) (dT : M.mem δ T)
    {κ P : M.Domain} (ok : M.IsOrdinal κ) (kT : M.mem κ T) (pV : M.mem P V) (vt : M.mem V T) :
    ∃ ν f, M.mem ν T ∧ M.IsCardinal I ν ∧ M.mem w ν ∧ M.mem κ ν ∧ M.mem f T ∧
      M.IsSetInjectionFromTo I f P ν := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible CM sc
  have od := reg.isCardinal.1
  have dt := ZF.v_ordinal_height_l Z rank od dT
  have kt := ZF.v_ordinal_height_l Z rank ok kT
  have both : ∃ ν, M.mem ν θ ∧ M.IsCardinal I ν ∧ M.mem δ ν ∧ M.mem κ ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok od with eq | kd | dk
    · obtain ⟨ν,h,c,d⟩ := stronger_budget_below (CM:=CM) strong dt
      exact ⟨ν,h,c,d,eq.symm ▸ d⟩
    · obtain ⟨ν,h,c,d⟩ := stronger_budget_below (CM:=CM) strong dt
      exact ⟨ν,h,c,d,c.1.transitive δ d κ kd⟩
    · obtain ⟨ν,h,c,k⟩ := stronger_budget_below (CM:=CM) strong kt
      exact ⟨ν,h,c,c.1.transitive κ k δ dk,k⟩
  obtain ⟨ν,νθ,card,dν,kν⟩ := both
  have νT := ZF.v_ordinal_mem_l I Z rank νθ
  obtain ⟨μ,μδ,f₀,hf₀⟩ := ZFC.inaccessible_member_small_l CM hw wd reg sl crit pV
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I
    (card.1.transitive.memberSubset (card.1.transitive δ dν μ μδ))
  obtain ⟨f,hf⟩ := ZF.exists_compositionInjection Z I hf₀ hg
  have pt := v_transitive_l I rank V vt P pV
  obtain ⟨B,bT,PB,νB⟩ := v_joint_bound_l I rank pt νT
  have fT := v_relation_mem_l I rank lim bT (F:=f) (fun p hp => by
    obtain ⟨x,y,h⟩ := hf.1.1.1 p hp
    exact ⟨x,PB x (hf.1.input_mem_of_pairMember ⟨p,h,hp⟩),
      y,νB y (hf.1.output_mem_of_pairMember ⟨p,h,hp⟩),h⟩)
  exact ⟨ν,f,νT,card,card.1.transitive δ dν w wd,kν,fT,hf⟩

#print axioms native_probe_auxiliary_budget

variable {X : M.Domain} {j c : M.Domain → N.Domain} {s W π σ : N.Domain}
variable (seed : Seed CM CN δ T j s) (cut : CutCopy M N T j s W π σ c)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
variable (nX : Nonempty {x // N.mem x (j X)})
local_alias "D" => rt_model_l T nT
local_alias "Jt" => rt_model_l (j T) nJ
local_alias "K" => rt_model_l (j X) nX
variable (CD : D.Models ZFC) (CA : Jt.Models ZFC)
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "ZA" => ZFC.models_zf_l CA
variable {P R d : D.Domain} {H : M.Domain → Prop}
local_alias "Born" => extension_l D ZD P R P (fun q => H q.val)
local_alias "Outer" => extension_l M Z P.val R.val P.val H

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously uses the fixed chart (not a newly chosen realization) on the
specified original native tuple and eight prefix values. There is no name
or budget compatibility premise about an unknown lifted map. -/
theorem fixed_chart_hits_probe_and_reads_tree_names
    (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V) (rank : V_d I θ T)
    (strong : M.IsStrongLimitCardinal I θ) (lim : M.IsLimitOrdinal θ) (vt : M.mem V T)
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tj : N.mem (j T) (j X))
    (wX : N.mem W (j X)) (real : FullMap K M)
    (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    (dv : d.val = δ) (pV : M.mem P.val V) (rV : M.mem R.val V)
    (O : Cond_order_d D P R P) (gen : Generic_d M P.val R.val P.val H)
    (gD : Generic_d D P R P (fun q => H q.val)) (hw : M.IsOmega w) (wd : M.mem w δ)
    {κ : M.Domain} (ok : M.IsOrdinal κ) (κT : M.mem κ T)
    (l : D.Domain → Born.Domain) (lg : ∀ x, Gval_d D P R P (fun q => H q.val) x (l x))
    (k : M.Domain → Outer.Domain) (kg : ∀ x, Gval_d M P.val R.val P.val H x (k x))
    (τ : Fin 5 → D.Domain) (x : Fin 5 → Born.Domain)
    (treeNames : ∀ n, Qval_d D P R P (fun q => H q.val) (τ n) (x n))
    (t : Fin 8 → M.Domain) (v : Fin 8 → Outer.Domain)
    (probeNames : ∀ n, M.mem (t n) T ∧ Qval_d M P.val R.val P.val H (t n) (v n)) :
    let jt : D.Domain → Jt.Domain := fun y => ⟨j y.val,(Elementary.mem seed.el y.val T).mpr y.property⟩
    let a := (actual_image_rank_inclusion nJ nX tj tt tr).composed real
    let G' := Em_generic_d jt (fun y => H y.val)
    let E := extension_l Jt ZA (jt P) (jt R) (jt P) G'
    ∃ _CE : E.Models ZFC, ∃ lift : Born.Domain → E.Domain, Elementary Born E lift ∧
      ∃ (r : FullMap E Outer) (u : E.Domain), SetCoveredStage r u ∧ r.map u = k κ ∧ E.mem u (lift (l d)) ∧
        (∀ y, M.mem y T → ∀ z, Qval_d M P.val R.val P.val H y z → ∃ q, r.map q = z) ∧
        (∃ q : Fin 8 → E.Domain, ∀ n, r.map (q n) = v n) ∧
        (∀ n, Qval_d M P.val R.val P.val H (a.map (jt (τ n))) (r.map (lift (x n)))) := by
  intro jt a G' E
  obtain ⟨ν,f,νT,νc,wν,κν,fT,inj⟩ := native_probe_auxiliary_budget (CM:=CM) sc crit rank strong lim hw wd
    (dv ▸ d.property) ok κT pV vt
  obtain ⟨all,budgets⟩ := chart_restriction_realizes_probe_budgets CM CN seed cut sc rank lim crit vt
    tt tr tj wX nJ nX real fixed
  obtain ⟨b,_,ab,cov,_⟩ := budgets ν νT
  obtain ⟨ce,lift,el,forward,r,u,cover,ku,small,hit,reads,_⟩ :=
    realized_native_prefix_comparison seed nT nJ CD CA a cut sc crit rank lim vt all dv pV rV
      O gen gD hw wd ok κT κν νc wν fT inj ab cov l lg k kg
  exact ⟨ce,lift,el,r,u,cover,ku,small,hit,Classical.axiomOfChoice
    (fun n => hit (t n) (probeNames n).1 (v n) (probeNames n).2),
    fun n => reads _ _ (forward _ _ (treeNames n))⟩

#print axioms fixed_chart_hits_probe_and_reads_tree_names
end UltimateL.Intro.WeakCollapse
