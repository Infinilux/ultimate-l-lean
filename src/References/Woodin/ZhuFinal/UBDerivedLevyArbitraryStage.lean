import UBDerivedInverseNativeL
import UltimateL_BoundedLevyRows
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_native_stage_extension {ω lam α X P R Y C S:W.Domain}
    (hw:W.IsOmega ω) (oa:W.IsOrdinal α) (sub:W.MemberSubset α lam)
    (full:Levy Z ω lam X P R) (small:Levy Z ω α Y C S)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g) :
    let h := fun p=>W.mem p C∧g p
    let D := extension_l W Z C S C h
    let E := extension_l W Z P R P g
    ∃ _gl:Generic_d W C S C h,∃ i:FullMap D E,
      (∀ τ y,Qval_d W C S C h τ y→Qval_d W P R P g τ (i.map y))∧
      ∀ a y,Gval_d W C S C h a y→Gval_d W P R P g a (i.map y) := by
  intro h D E
  let OL := Levy.poset Z small
  let O := Levy.poset Z full
  obtain ⟨F,reg,edge⟩ := UltimateL.Sealing.Levy.CheckedRows.initial_embedding CW small full oa sub hw
  have same : Pull_generic_d W F g=h := by
    funext p; apply propext
    exact ⟨fun ⟨q,pq,gq⟩=>let ⟨hp,eq⟩ := (edge p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩=>⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have gl : Generic_d W C S C h := same ▸ reg_generic_l OL O Z reg generic
    (reg.pull_inhabited_l OL Z generic)
  have lift := stage_extension_l OL O Z reg generic (same.symm ▸ gl.inhabited)
  rw [same] at lift
  obtain ⟨i₀,value,full',inj⟩ := lift
  let i : FullMap D E := ⟨i₀,inj,full'⟩
  have idF (p q:W.Domain) : Entry_d W p q F↔W.mem p C∧q=p :=
    (edge p q).trans (and_congr_right fun _=>eq_comm)
  have keep τ y (hy:Qval_d W C S C h τ y) : Qval_d W P R P g τ (i.map y) :=
    value y τ τ hy (nmap_identity_l Z idF (qval_name_l hy))
  exact ⟨gl,i,keep,fun a y ⟨b,t,bh,ck,ty⟩=>⟨b,t,bh.2,ck,keep t y ty⟩⟩

include CW in
/-- Projection of a tree on a fixed bounded-stage real is absolute
between that actual ZFC quotient and the larger quotient (or any
full-map realization), not a statement about new reals. -/
theorem vp_native_tree_projection {ω lam α X P R Y C S:W.Domain}
    (hw:W.IsOmega ω) (oa:W.IsOrdinal α) (sub:W.MemberSubset α lam)
    (full:Levy Z ω lam X P R) (small:Levy Z ω α Y C S)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g) :
    let h := fun p=>W.mem p C∧g p
    let D := extension_l W Z C S C h
    let E := extension_l W Z P R P g
    let ZE := preserves_zf_l (Levy.poset Z full) Z generic
    ∃ gl:Generic_d W C S C h,∃ i:FullMap D E,
      let ZD := preserves_zf_l (Levy.poset Z small) Z gl
      let JD := kp_pair_l (ZF.modelsKP ZD)
      let JE := kp_pair_l (ZF.modelsKP ZE)
      (∀ τ y,Qval_d W C S C h τ y→Qval_d W P R P g τ (i.map y))∧
      ∀ w A Γ F T x:D.Domain,
        D.IsOmega w→D.IsCartesianProduct JD Γ w A→Fseq_space_d JD w Γ F→Tree_d F T→
        D.IsSetFunctionFromTo JD x w w→
        (Tp_projection_d JD w w Γ F T x↔Tp_projection_d JE (i.map w) (i.map w) (i.map Γ) (i.map F) (i.map T) (i.map x)) := by
  intro h D E ZE
  obtain ⟨gl,i,keep,ground⟩ := vp_native_stage_extension CW hw oa sub full small generic
  let ZD := preserves_zf_l (Levy.poset Z small) Z gl
  let CD := preserves_zfc_l (Levy.poset Z small) CW gl
  let JD := kp_pair_l (ZF.modelsKP ZD)
  let JE := kp_pair_l (ZF.modelsKP ZE)
  refine ⟨gl,i,keep,fun w A Γ F T x omega pair space tree fn=>?_⟩
  have omega' := image_omega_kp_l i.map i.inj i.full ZD (ZF.modelsKP ZE) omega
  exact ⟨Tp_projection_d.image_l ZD ZE i.map i.inj i.full pair,
    tp_projection_reflect_l ZD ZE i.map i.inj i.full omega omega' (ZFC.dc_l JD CD omega) pair space tree fn⟩

#print axioms vp_native_stage_extension
#print axioms vp_native_tree_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka
