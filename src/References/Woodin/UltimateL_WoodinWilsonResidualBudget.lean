import UltimateL_WoodinWilsonResidualProbe

/-! # From the lifted size bound to every residual generic

Transport the two factors and their literal product along the target's
full outer inclusion. Apply the lifted Wilson bound to that product, then
descend through the already specified outer first generic. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w
variable {A : Structure.{u}} {B : Structure.{v}} {D : Structure.{w}}

private theorem checked_product_presentation (ZB : B.Models ZF) (ZD : D.Models ZF)
    (k : FullMap B D) {P R Q S J V : B.Domain} (prod : Prod_d ZB P R Q S J V) :
    Prod_d ZD (k.map P) (k.map R) (k.map Q) (k.map S) (k.map J) (k.map V) := by
  have ent := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP ZB)) ZD.1
  refine ⟨image_product_l k.map k.inj k.full prod.pair,fun c d => ⟨?_,?_⟩⟩
  · intro cd
    obtain ⟨c,d,old,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full cd
    obtain ⟨hc,hd,p,q,r,s,cp,dp,pr,qs⟩ := (prod.order c d).mp old
    exact ⟨k.mem.mpr hc,k.mem.mpr hd,k.map p,k.map q,k.map r,k.map s,
      image_kpair_l k.map k.full cp,image_kpair_l k.map k.full dp,(ent p r R).mp pr,(ent q s S).mp qs⟩
  · rintro ⟨hc,hd,p,q,r,s,cp,dp,pr,qs⟩
    obtain ⟨c,hc₀,rfl⟩ := (k.full J c).mp hc
    obtain ⟨d,hd₀,rfl⟩ := (k.full J d).mp hd
    obtain ⟨p,q,cp₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full cp
    obtain ⟨r,s,dp₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full dp
    exact (ent _ _ V).mp ((prod.order c d).mpr ⟨hc₀,hd₀,p,q,r,s,cp₀,dp₀,
      (ent p r R).mpr pr,(ent q s S).mpr qs⟩)

/-- One lifted small-forcing certificate and one target cardinal budget
suffice for an actual forced cover by the same lifted pair in the
fixed intermediate extension. This does not construct the seed, the
elementary stage lift or its small-name coverage. -/
theorem lifted_wilson_residual_probe_cover
    (ZA : A.Models ZF) (CB : B.Models ZFC) (ZD : D.Models ZF)
    {j : A.Domain → B.Domain} (el : Elementary A B j)
    {δ ω Y F T S : A.Domain} (hw : A.IsOmega ω)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ ω Y F T S)
    (k : FullMap B D)
    {P R Q U J V μ L p : B.Domain}
    (prod : Prod_d (ZFC.models_zf_l CB) P R Q U J V)
    (first : Cond_order_d B P R P) (next : Cond_order_d B Q U Q)
    (O : Cond_order_d B J V J) (top : ∀ c, B.mem c P → Entry_d B c p R)
    (card : B.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j δ))
    (muBelow : B.mem μ (j δ))
    (budget : B.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j ω) μ)
    (sizeP : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) P μ)
    (sizeQ : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) Q μ)
    (letters : B.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j Y) (j ω) L)
    (count : ∃ x : Nat → D.Domain, Function.Surjective x)
    (covered : SetCoveredStage k μ)
    {H : D.Domain → Prop} (gen : Generic_d D (k.map P) (k.map R) (k.map P) H)
    (atp : H (k.map p))
    (l : FullMap D (extension_l D ZD (k.map P) (k.map R) (k.map P) H))
    (ground : ∀ x, Gval_d D (k.map P) (k.map R) (k.map P) H x (l.map x)) :
    Cr_force_cover_d (M := extension_l D ZD (k.map P) (k.map R) (k.map P) H)
      (l.map (k.map Q)) (l.map (k.map U)) (l.map (k.map (j ω))) (l.map (k.map (j Y)))
      (l.map (k.map (j F))) (l.map (k.map (j T))) (l.map (k.map (j S))) := by
  let ZB := ZFC.models_zf_l CB
  have prodD := checked_product_presentation ZB ZD k prod
  have firstD := image_cond_order_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full first
  have nextD := image_cond_order_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full next
  have ordD := image_cond_order_l (ZF.modelsKP ZB) ZD.1 k.map k.inj k.full O
  have topD c (hc : D.mem c (k.map P)) : Entry_d D c (k.map p) (k.map R) := by
    obtain ⟨x,hx,rfl⟩ := (k.full P c).mp hc
    exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP ZB)) ZD.1 _ _ _).mp (top x hx)
  have cov := lifted_wilson_combined_product_cover ZA CB ZD el hw bound k prod O card muBelow budget
    sizeP sizeQ letters count covered
  exact wilson_residual_probe_cover ZD prodD firstD nextD ordD topD gen atp l ground count cov

#print axioms lifted_wilson_residual_probe_cover
end UltimateL.Intro.WeakCollapse
