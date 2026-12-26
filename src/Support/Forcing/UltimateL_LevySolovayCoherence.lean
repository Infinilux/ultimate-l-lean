import UltimateL_LevySolovayRows
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! # Finite-word coherence of the one actual renewed stage row
Existing finite-word pushforward reflection and preservation compare
each pair over the same ground measures. The renewed row is internal
to the single bounded stage obtained by checked-row capture. -/

namespace UltimateL.Sealing.LevySolovay
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
private theorem equal_checked_carriers {N : Structure.{u}} (e : FullMap M N)
    {X Y : M.Domain} {U : N.Domain}
    (u : FilterZF.IsFilter_d (ℳ := N) (e.map X) U)
    (v : FilterZF.IsFilter_d (ℳ := N) (e.map Y) U) : X = Y :=
  Z.1.eq_of_same_members X Y (fun _x =>
    ⟨fun hx => e.mem.mp (v.1 _ u.2.1 _ (e.mem.mpr hx)),
      fun hy => e.mem.mp (u.1 _ v.2.1 _ (e.mem.mpr hy))⟩)

variable {w δ K P S X κ μ k alphabet : M.Domain} {G : M.Domain → Prop}
variable (high : Levy Z w δ K P S) (gen : Generic_d M P S P G)
local_alias "L" => extension_l M Z P S P G
local_alias "OL" => Levy.poset Z high
local_alias "ZL" => preserves_zf_l OL Z gen
variable (e : FullMap M L) (ground : ∀ x, Gval_d M P S P G x (e.map x))

include high gen ground in
/-- Actual global finite-word coherence of the bounded renewed row.
The high-stage row is already coherent; no promise of branch
existence or of which reals its system accepts is an input or output
of this theorem. -/
theorem capture_coherent_tower
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ)
    {F Y : L.Domain} (fn : Fn0_d (e.map w) Y F)
    (each : ∀ n, M.mem n w → ∀ V, Rd_entry_d (e.map n) V F →
      ∃ D₀, Rq_words_d n alphabet D₀ ∧ M.MemberSubset D₀ X ∧
        FilterZF.Maximal_d (ℳ := L) (e.map D₀) V ∧
        Ed_complete_d (e.map κ) (e.map D₀) V)
    (coh : Td_coherent_tower_d (e.map alphabet) F) :
    ∃ α, M.mem α δ ∧ ∃ K₀ P₀ S₀, Levy Z w α K₀ P₀ S₀ ∧
      let H := fun p => M.mem p P₀ ∧ G p
      let E₀ := extension_l M Z P₀ S₀ P₀ H
      Generic_d M P₀ S₀ P₀ H ∧
      ∃ (j : FullMap M E₀) (i : FullMap E₀ L),
        (∀ a, Gval_d M P₀ S₀ P₀ H a (j.map a)) ∧ (∀ a, i.map (j.map a) = e.map a) ∧
        ∃ Y₀ V₀, Fn0_d (j.map w) Y₀ V₀ ∧ Td_coherent_tower_d (j.map alphabet) V₀ ∧
          ∀ n A₀ A, Rd_entry_d (j.map n) A₀ V₀ → Rd_entry_d (e.map n) A F →
            ∃ Dₙ U, Rq_words_d n alphabet Dₙ ∧
              FilterZF.Maximal_d (ℳ := M) Dₙ U ∧ Ed_complete_d κ Dₙ U ∧
              FilterZF.Maximal_d (ℳ := E₀) (j.map Dₙ) A₀ ∧ Ed_complete_d (j.map κ) (j.map Dₙ) A₀ ∧
              (∀ T, E₀.mem T A₀ ↔ E₀.MemberSubset T (j.map Dₙ) ∧
                ∃ B, M.mem B U ∧ E₀.MemberSubset (j.map B) T) ∧
              (∀ T, L.mem T A ↔ L.MemberSubset T (e.map Dₙ) ∧
                ∃ B, M.mem B U ∧ L.MemberSubset (e.map B) T) := by
  have carriers n (hn : M.mem n w) V (nv : Rd_entry_d (e.map n) V F) : ∃ D₀, M.MemberSubset D₀ X ∧
      FilterZF.Maximal_d (ℳ := L) (e.map D₀) V ∧ Ed_complete_d (e.map κ) (e.map D₀) V := by
    obtain ⟨D₀,_,left⟩ := each n hn V nv
    exact ⟨D₀,left⟩
  obtain ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,Q,τ,R₀,Y₀,V₀,_,_,fR,actual,stable⟩ :=
    capture_renewed_rows C high gen e ground hw wδ reg sl hμ size fn carriers
  let E₀ := extension_l M Z P₀ S₀ P₀ (fun p => M.mem p P₀ ∧ G p)
  let Z₀ := preserves_zf_l (Levy.poset Z low) Z h
  have hwL := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZL) hw
  have hw₀ := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP Z₀) hw
  have synchronized n A₀ A (na₀ : Rd_entry_d (j.map n) A₀ V₀) (na : Rd_entry_d (e.map n) A F) :
      ∃ Dₙ U, Rq_words_d n alphabet Dₙ ∧
        FilterZF.Maximal_d (ℳ := M) Dₙ U ∧ Ed_complete_d κ Dₙ U ∧
        FilterZF.Maximal_d (ℳ := E₀) (j.map Dₙ) A₀ ∧ Ed_complete_d (j.map κ) (j.map Dₙ) A₀ ∧
        FilterZF.Maximal_d (ℳ := L) (e.map Dₙ) A ∧
        (∀ T, E₀.mem T A₀ ↔ E₀.MemberSubset T (j.map Dₙ) ∧
          ∃ B, M.mem B U ∧ E₀.MemberSubset (j.map B) T) ∧
        (∀ T, L.mem T A ↔ L.MemberSubset T (e.map Dₙ) ∧
          ∃ B, M.mem B U ∧ L.MemberSubset (e.map B) T) := by
    have hn := e.mem.mp (fn.bound_l na).1
    obtain ⟨Dₙ,words,_,aU,_⟩ := each n hn A na
    obtain ⟨U,uQ,nu⟩ := fR.2.1 (j.map n) (j.mem.mpr hn)
    obtain ⟨U,_,rfl⟩ := (j.full Q U).mp uQ
    obtain ⟨D',_,ultra,comp,au₀,co₀,basis₀,basis⟩ := stable n U A₀ A nu na₀ na
    have other : FilterZF.IsFilter_d (ℳ := L) (e.map D') A := by
      have hbase := (basis (e.map D')).mpr ⟨fun _ m => m,D',ultra.1.2.1,fun _ m => m⟩
      exact ⟨fun T tA => ((basis T).mp tA).1,hbase,
        fun T T' ht ss ts => (basis T').mpr ⟨ts,((basis T).mp ht).2.imp
          (fun _ h => ⟨h.1,fun x hx => ss x (h.2 x hx)⟩)⟩,
        aU.1.2.2.2⟩
    have eq := equal_checked_carriers C e other aU.1
    subst D'
    exact ⟨Dₙ,U,words,ultra,comp,au₀,co₀,aU,basis₀,basis⟩
  refine ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,Y₀,V₀,actual,?_,?_⟩
  · intro n m A₀ B₀ na₀ mb₀ nm
    obtain ⟨n₁,nw,rfl⟩ := (j.full w n).mp (actual.bound_l na₀).1
    obtain ⟨m₁,mw,rfl⟩ := (j.full w m).mp (actual.bound_l mb₀).1
    have sub := (image_subset_iff_l j.map j.inj j.full).mp nm
    obtain ⟨A,_,na⟩ := fn.2.1 (e.map n₁) (e.mem.mpr nw)
    obtain ⟨B,_,mb⟩ := fn.2.1 (e.map m₁) (e.mem.mpr mw)
    obtain ⟨D₁,U,words₁,baseU,_,lowU,_,highU,basisU₀,basisU⟩ := synchronized n₁ A₀ A na₀ na
    obtain ⟨D₂,V,words₂,baseV,_,lowV,_,highV,basisV₀,basisV⟩ := synchronized m₁ B₀ B mb₀ mb
    have full : Rq_project_at_d (e.map alphabet) (e.map n₁) (e.map m₁) A B :=
      coh _ _ _ _ na mb ((image_subset_iff_l e.map e.inj e.full).mpr sub)
    have groundProj := (rq_project_image_l Z ZL e.map e.inj e.full hw hwL nw mw sub
      words₁ words₂ baseU.1 baseV.1 highU highV basisU basisV).mpr full
    exact (rq_project_image_l Z Z₀ j.map j.inj j.full hw hw₀ nw mw sub
      words₁ words₂ baseU.1 baseV.1 lowU lowV basisU₀ basisV₀).mp groundProj
  · intro n A₀ A na₀ na
    obtain ⟨Dₙ,U,words,ultra,comp,lowUl,lowCo,_,basis₀,basis⟩ :=
      synchronized n A₀ A na₀ na
    exact ⟨Dₙ,U,words,ultra,comp,lowUl,lowCo,basis₀,basis⟩

#print axioms capture_coherent_tower

end UltimateL.Sealing.LevySolovay
