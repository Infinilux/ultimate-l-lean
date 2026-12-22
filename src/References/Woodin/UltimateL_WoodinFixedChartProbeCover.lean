import UltimateL_WoodinFixedChartNamedLift
import UltimateL_WoodinNativeFixedProbeCover

/-! # The literal raised names of the actual subsequent probe
From the ambient low-stage presentation and its eight names, produce
full-collapse readings of the very chart images of the native names.
The forcing certificate uses these very readings, without choosing or
postulating a second native map or any equality of probing embeddings.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M N : Structure.{u}} {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ θ T V X w P R : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P R P G
variable (e : FullMap M E) (a : OrdinaryHCStage (w:=w) (δ:=δ) (P:=P) (R:=R) (G:=G) CM e)
variable {j c : M.Domain → N.Domain} {s W π σ : N.Domain}
variable (seed : UltimateL.CaptureModel.Seed CM CN δ T j s) (cut : CutCopy M N T j s W π σ c)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
variable (nX : Nonempty {x // N.mem x (j X)})
local_alias "D" => rt_model_l T nT
local_alias "Jt" => rt_model_l (j T) nJ
local_alias "K" => rt_model_l (j X) nX
variable (CD : D.Models ZFC) (CJ : Jt.Models ZFC)
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "ZJ" => ZFC.models_zf_l CJ
variable (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V)
variable (ground : V_d I θ T) (lim : M.IsLimitOrdinal θ) (strong : M.IsStrongLimitCardinal I θ)
variable (vt : M.mem V T) (hw : M.IsOmega w) (wd : M.mem w δ) (wT : M.mem w T) (dT : M.mem δ T)
variable (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tj : N.mem (j T) (j X))
variable (wX : N.mem W (j X)) (real : FullMap K M)
variable (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
variable (pV : M.mem a.P₀ V) (rV : M.mem a.R₀ V)
local_alias "p₀" => (⟨a.P₀,v_transitive_l I ground V vt a.P₀ pV⟩ : D.Domain)
local_alias "r₀" => (⟨a.R₀,v_transitive_l I ground V vt a.R₀ rV⟩ : D.Domain)
local_alias "H" => fun (q : D.Domain) => D.mem q p₀ ∧ G q.val
local_alias "A" => extension_l D ZD p₀ r₀ p₀ H
variable (O : Cond_order_d D p₀ r₀ p₀) (g : Generic_d D p₀ r₀ p₀ H)
variable (l : FullMap D A) (lg : ∀ x, Gval_d D p₀ r₀ p₀ H x (l.map x))
local_alias "ZA" => preserves_zf_l O ZD g
local_alias "w₀" => (⟨w,wT⟩ : D.Domain)
local_alias "d₀" => (⟨δ,dT⟩ : D.Domain)
local_alias "I₀" => kp_pair_l (ZF.modelsKP ZA)
local_alias "Lt" => a.model
local_alias "Zt" => ZFC.models_zf_l a.zfc
local_alias "It" => kp_pair_l (ZF.modelsKP Zt)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
include cut sc crit lim strong hw wd fixed lg CJ in
theorem actual_probe_cover_by_exact_raised_names
    {B S : E.Domain} (p : FixedProbeProduct CM e a B S)
    {κ : M.Domain} (ok : M.IsOrdinal κ) (κT : M.mem κ T) (budget : a.j.map κ = p.data 0)
    {f h : Lt.Domain}
    (size₀ : Lt.IsSetInjectionFromTo It f (a.j.map p.B) (p.data 0))
    (size₁ : Lt.IsSetInjectionFromTo It h (p.data 2) (p.data 0))
    (t : Fin 8 → M.Domain) (names : ∀ n, M.mem (t n) T ∧ Qval_d M a.P₀ a.R₀ a.P₀
      (fun q => M.mem q a.P₀ ∧ G q) (t n) (FixedProbeProduct.presentation CM e a p f h n))
    (count : ∃ en : Nat → M.Domain, Function.Surjective en)
    {R₀ X₀ : A.Domain} (x : Fin 5 → A.Domain) (τ : Fin 5 → D.Domain)
    (vτ : ∀ n, Qval_d D p₀ r₀ p₀ H (τ n) (x n))
    (pair : GroundPair ZA (l.map w₀) R₀ X₀ (x 0) (x 1) (x 2) (x 3) (x 4))
    (below : WilsonCoverBelow I₀ (l.map d₀) (l.map w₀) (x 1) (x 2) (x 3) (x 4))
    (card : A.IsCardinal I₀ (l.map d₀)) :
    let jt : D.Domain → Jt.Domain := fun y => ⟨j y.val,(Elementary.mem seed.el y.val T).mpr y.property⟩
    let ar := (actual_image_rank_inclusion nJ nX tj tt tr).composed real
    ∃ b : Fin 5 → E.Domain,
      (∀ n, Qval_d M P R P G (ar.map (jt (τ n))) (b n)) ∧
      ForcesChecked B S complement_m (fun n => [e.map w,b 1,b 2,b 3,b 4].get n) := by
  intro jt ar
  let F := FixedProbeProduct.presentation CM e a p f h
  obtain ⟨ce,lift,el,r,u,cov,ru,ul,hit,_,read⟩ :=
    fixed_chart_hits_probe_and_reads_tree_names seed cut nT nJ nX CD CJ
      sc crit ground strong lim vt tt tr tj wX real fixed (d:=d₀) rfl pV rV O a.gen g hw wd
      ok κT l.map lg a.j.map a.ground τ x vτ t F names
  let C₀ := preserves_zfc_l O CD g
  have force := fixed_probe_forces_native_lift CM e a p C₀ ce hw el r pair below card
    (ru.trans budget) ul cov count hit size₀ size₁ t names
  let b := fun n => p.i.map (r.map (lift (x n)))
  have wo := Elementary.omega el pair.1.1
  have wl := image_omega_kp_l r.map r.inj r.full (ZFC.models_zf_l ce) (ZF.modelsKP Zt) wo
  have we := image_omega_kp_l a.j.map a.j.inj a.j.full Z (ZF.modelsKP Zt) hw
  have eq : p.i.map (r.map (lift (l.map w₀))) = e.map w :=
    (congrArg p.i.map (wl.eq_l Zt.1 we)).trans (p.checked w)
  rw [eq] at force
  exact ⟨b,fun n => p.names _ _ (read n),force⟩

#print axioms actual_probe_cover_by_exact_raised_names
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
