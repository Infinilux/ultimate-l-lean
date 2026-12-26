import UltimateL_WoodinGHSteelWeakProjectionClosure

/-! A high weak output for the negated real quantifier reads the same
formula in any genuinely small generic extension, including all its
new witness reals. A different tower used to construct the weak
output never enters the generic readback. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

section Generic
variable {w B U : M.Domain} (O : Cond_order_d M B U B) {G : M.Domain → Prop}
    (g : Generic_d M B U B G)
local_alias "E" => extension_l M Z B U B G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include C O g in
set_option maxHeartbeats 2400000 in
theorem steel_weak_neg_exists_generic
    {X Q F T MPool κ X' Q' F' S U' k W τ Dig S_B Pwr μ b : M.Domain}
    (hw : M.IsOmega w) (gb : G b) (digits : Npair_d I w Dig)
    (src : SteelWeakRows C w κ X Q F T MPool) (dst : SteelWeakRows C w k X' Q' F' S U')
    (e : FullMap M E) (ck : ∀ a t, Check_d M b a t → Qval_d M B U B G t (e.map a))
    (names : M.IsCartesianProduct I S_B w B) (pn : M.IsPowerSetOf Pwr S_B)
    (ps : M.CardinalLessOrEqual I Pwr μ) (mκ : M.mem μ κ) (mk : M.mem μ k)
    (pw : M.IsPowerSetOf W w) (ws : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (τκ : M.mem τ κ)
    (ok : M.IsOrdinal k) (wk : M.mem w k) (τk : M.mem τ k)
    (read : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q' F' S x ↔
      ¬ ∃ y r, Fn0_d w w y ∧ Rp_d I Dig x y r ∧ Tp_projection_d I w w Q F T r)) :
    ∀ x, Fn0_d (e.map w) (e.map w) x → (Tp_projection_d J (e.map w) (e.map w)
      (e.map Q') (e.map F') (e.map S) x ↔
        ¬ ∃ y r, Fn0_d (e.map w) (e.map w) y ∧ Rp_d J (e.map Dig) x y r ∧
          Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) r) := by
  obtain ⟨C₀,R,Y,j,H,P₀,D,labels,hs,pull,pt,sc,pool,truth⟩ := rq_real_projection_l Z C
    hw src.pair digits src.words src.tree src.small src.pool src.exactness
  obtain ⟨Λ,Y₁,H₁,T₁,pair₁,hs₁,tt,negative,force⟩ := rq_bounded_complement_l C
    hw labels.new hs pt sc pw ws oκ wκ τκ pool truth
  obtain ⟨Λ',Y₂,H₂,T₂,pair₂,hs₂,tt₂,negative',force'⟩ := rq_bounded_complement_l C
    hw dst.pair dst.words dst.tree dst.small pw ws ok wk τk dst.pool dst.exactness
  obtain ⟨_,_,new⟩ := force O g e.map gb e.inj e.full ck mκ names pn ps
  obtain ⟨_,_,new'⟩ := force' O g e.map gb e.inj e.full ck mk names pn ps
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have pull' := image_tree_pullback_l Z ZE e.map e.inj e.full labels.bij.1.1 src.words pull
  have labels' := labels.image_l Z ZE e.map e.inj e.full
  have s' := image_fseq_l Z ZE e.map e.inj e.full hw hw' hs
  have w' := image_fseq_l Z ZE e.map e.inj e.full hw hw' src.words
  have same x fx :
      Tp_projection_d I w w Q' F' S x ↔ Tp_projection_d I w w Y₁ H₁ T₁ x :=
    (read x fx).trans ((not_congr (labels.projection_l Z hw src.words hs pull fx).symm).trans (negative x fx).symm)
  have agreement := rq_projection_equal_image_l Z ZE e.map e.inj e.full hw hw'
    (ZFC.dc_l I C hw) dst.pair pair₂ pair₁ labels.new dst.words hs₂ hs₁ hs dst.tree tt₂ tt pt same
    negative' (fun x fx => ⟨fun p h => (negative x fx).mp h p,
      fun np => Classical.byContradiction fun notp => np ((negative x fx).mpr notp)⟩)
    (fun x fx => (Classical.em _).elim Or.inl (fun no => .inr ((new' x fx).2.mpr no)))
    (fun x fx => (Classical.em _).elim (fun yes => .inr yes) (fun no => .inl ((new x fx).2.mpr no)))
  exact fun x fx => (agreement x).trans (((new x fx).2).trans
    (not_congr (labels'.projection_l ZE hw' w' s' pull' fx)))

end Generic
#print axioms steel_weak_neg_exists_generic
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
