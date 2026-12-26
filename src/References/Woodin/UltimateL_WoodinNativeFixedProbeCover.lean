import UltimateL_WoodinNativeActualTailProduct
import UltimateL_WoodinNamedProbeProduct
import UltimateL_PrelimCutTransfer

/-! # Final probe consumer: no assumed product coverage, no new generic
On the *same* realized low stage, pull back the eight actual selected names;
apply the elementary image of the native Wilson bound to their literal
product, then send its forcing conclusion through the fixed ordinary tail.
The final arbitrary poset and original ground filter never change. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w δ P U : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E) (s : OrdinaryHCStage (w:=w) (δ:=δ) C e)
local_alias "D" => s.model
local_alias "ZD" => ZFC.models_zf_l s.zfc
local_alias "IJ" => kp_pair_l (ZF.modelsKP ZD)
variable {V W : E.Domain} (p : FixedProbeProduct C e s V W)

/-- Consumes the specific same-stage hit property and eight names provided
by the fine-seed comparison. The native Wilson certificate is enough: the
argument never requests coverage as an assumption for this large product. -/
theorem fixed_probe_forces_native_lift
    {A : Structure.{v}} {Tgt : Structure.{u}} (CA : A.Models ZFC) (CT : Tgt.Models ZFC) (hw : M.IsOmega w)
    {j : A.Domain → Tgt.Domain} (el : Elementary A Tgt j) (k : FullMap Tgt D)
    {w₀ R₀ X Ω Y F T S δ₀ : A.Domain}
    (pair : GroundPair (ZFC.models_zf_l CA) w₀ R₀ X Ω Y F T S)
    (native : WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) δ₀ w₀ Y F T S)
    (deltaCard : A.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CA))) δ₀)
    {b : Tgt.Domain} (budgetEq : k.map b = p.data 0) (lt : Tgt.mem b (j δ₀))
    (covered : SetCoveredStage k b) (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {L : M.Domain} (hit : ∀ τ, M.mem τ L → ∀ x,
      Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) τ x → ∃ y, k.map y = x)
    {f g : D.Domain}
    (si : D.IsSetInjectionFromTo IJ f (s.j.map p.B) (p.data 0))
    (ti : D.IsSetInjectionFromTo IJ g (p.data 2) (p.data 0))
    (τ : Fin 8 → M.Domain) (names : ∀ n, M.mem (τ n) L ∧
      Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ n)
        (FixedProbeProduct.presentation C e s p f g n)) :
    ForcesChecked V W complement_m (fun n =>
      [p.i.map (k.map (j w₀)),p.i.map (k.map (j Y)),p.i.map (k.map (j F)),
       p.i.map (k.map (j T)),p.i.map (k.map (j S))].get n) := by
  let ZA := ZFC.models_zf_l CA
  let ZT := ZFC.models_zf_l CT
  let IJ' := kp_pair_l (ZF.modelsKP ZT)
  let a := FixedProbeProduct.presentation C e s p f g
  have oB := image_cond_order_l (ZF.modelsKP Z) ZD.1 s.j.map s.j.inj s.j.full (p.tail.poset C)
  obtain ⟨u,eq,prod,_,_,op,szP,szQ⟩ := exact_named_tail_probe_product Z
    (Levy.poset Z s.low) s.gen CT k hit τ a names oB p.nextOrder p.prod p.order
      (budgetEq.symm ▸ si) (budgetEq.symm ▸ ti)
  have pe : Pe_d j := fun φ fc ρ => (el φ fc ρ (image_env_l j ρ) (fun _ => rfl)).symm
  have card := (elementary_cardinal (ZF.modelsKP ZA) (ZF.modelsKP ZT) pe).mp deltaCard
  have cardb := KP.kp_cardinal_reflect_l (ZF.modelsKP ZT) (ZF.modelsKP ZD) k.map k.inj k.full
    (show D.IsCardinal IJ (k.map b) from budgetEq.symm ▸ p.budget.1.isCardinal)
  have hwₜ := Elementary.omega el pair.1.1
  have hwD := image_omega_kp_l k.map k.inj k.full ZT (ZF.modelsKP ZD) hwₜ
  have wD := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZD) hw
  have weq : k.map (j w₀) = s.j.map w := hwD.eq_l ZD.1 wD
  have wb : Tgt.mem (j w₀) b := k.mem.mp (by rw [weq,budgetEq]; exact p.budget.2.2.1)
  have inf : Tgt.IsInfiniteCardinal IJ' (j w₀) b :=
    ⟨cardb,ZF.exists_inclusionInjection ZT IJ' (cardb.1.transitive.memberSubset wb)⟩
  obtain ⟨en,onto⟩ := count
  have cd := extension_countable_l (B:=s.P₀) (R:=s.R₀) (z:=s.P₀)
    (G:=fun q => M.mem q s.P₀ ∧ G q) Z en onto
  let ρ : Env A 8 := ⟨fun n => [w₀,R₀,X,Ω,Y,F,T,S].get n,fun _ => w₀⟩
  let η := image_env_l j ρ
  let φ : Formula 1 8 := groundPair_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have hφ : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have old : Formula.satisfies ρ φ := (groundPair_sat_l ZA ρ _ _ _ _ _ _ _ _).mpr pair
  have newPair := (groundPair_sat_l ZT η (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp ((pe φ hφ ρ).mp old)
  have force := lifted_wilson_combined_product_cover ZA CT ZD el pair.1.1 native k prod op
    card lt inf ⟨u 6,szP⟩ ⟨u 7,szQ⟩ newPair.2.1 cd covered
  exact p.test CT k (j w₀) (j R₀) (j X) (j Ω) (j Y) (j F) (j T) (j S) weq newPair
    (by rw [eq 4,eq 5] at force; exact force)

#print axioms fixed_probe_forces_native_lift
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
