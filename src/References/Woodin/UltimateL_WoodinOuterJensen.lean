import UltimateL_WoodinJensenReflection
import UltimateL_WoodinDescentEndToEnd

/-! A single actual relative Jensen layer in the outer model reads all
its relatively OD reals. This does not assert that its code belongs to
the smaller HOD cut, or that the index lies below Θ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

include Z in
theorem definedOn_image (W : N.Models ZF) (e : FullMap N M) {Y x : N.Domain}
    (h : DefinedOn (M := N) Y x) : DefinedOn (M := M) (e.map Y) (e.map x) := by
  obtain ⟨hx,q,oq,hq,φ,cl,law⟩ := h
  have up := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp oq
  refine ⟨e.mem.mpr hx, e.map q, up, e.mem.mpr hq, φ, cl, ?_⟩
  intro y hy z
  obtain ⟨b,hb,rfl⟩ := (e.full Y y).mp hy
  let ρ := ((⟨fun _ => q, fun _ => q⟩ : Env N 2).push b).push Y
  let η := ((⟨fun i => [e.map q,z].get i, fun _ => e.map q⟩ : Env M 2).push
    (e.map b)).push (e.map Y)
  let args : Fin 2 → Term 4 := fun i => .bound i.succ.castSucc
  have same := lr_rel_arguments_l φ cl η (image_env_l e.map ρ) .newest .newest args args
    rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have image := delta0_image_l e.map e.inj e.full (lr_rel_delta_l φ .newest args) ρ
  have read : Formula.satisfies ρ (lr_rel_m φ .newest args) ↔ b = x := by
    let τ := ((⟨fun i => [q,q].get i, fun _ => q⟩ : Env N 2).push b).push Y
    exact (lr_rel_arguments_l φ cl ρ τ .newest .newest args args rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).trans (law b hb q)
  exact same.trans (image.symm.trans (read.trans ⟨congrArg e.map, fun h => e.inj h⟩))

set_option maxHeartbeats 800000 in
/-- Reflection in L(A,ℝ) and upward transfer of the *same* level and
definition. The equality with a rank is asserted only inside L(A,ℝ). -/
theorem uniform_relative_jensen {S : M.Domain} (tr : M.TransitiveSet S)
    (R : (relativeModel Z S).Domain) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z tr
    ∃ β α, ∃ Y : L.Domain, Ja_d (M := M) S β Y.val ∧
      V_d (kp_pair_l (ZF.modelsKP W)) α Y ∧ L.mem R Y ∧ Od_d (M := L) Y ∧
      ∀ x : L.Domain, L.mem x R →
        (Od_d (M := L) x ↔ DefinedOn (M := M) Y.val x.val) := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z tr
  have inner := la_inner_l Z tr
  let e : FullMap L M := ⟨Subtype.val, inner.inj, inner.full⟩
  obtain ⟨β,α,Y,lev,rank,_,ry,od,read⟩ := uniform_jensen_rank W (la_model_all_l Z tr) R
  have o := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp lev.1
  have up := ja_value_image_l e.map e.inj e.full lev.2
  refine ⟨β.val, α, Y, ⟨o, up⟩, rank, ry, od, ?_⟩
  intro x hx
  exact (read x hx).trans ⟨definedOn_image Z W e (Y := Y) (x := x),
    definedOn_pull Z W e (Y := Y) (x := x)⟩

theorem gap_has_outer_jensen {V : Structure.{0}} (C : V.Models ZFC)
    {R A S : V.Domain} (t : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)))
    (k : (d.model _).Models ZFC) (gap : Gap C t d k) :
    ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := d.model _) v r g ∧
      ∃ x, (d.model _).mem x r ∧ ¬ L_d (M := d.model _) x ∧
        ¬ ODCapture (ZFC.models_zf_l k) r g x ∧
        ∃ β Y, Ja_d (M := V) S β Y ∧ V.mem R Y ∧ DefinedOn (M := V) Y x.val.val.val := by
  obtain ⟨v,r,g,hr,hg,x,hx,nl,out,od,miss⟩ := gap_not_constructible C t d k gap
  let ZV := ZFC.models_zf_l C
  obtain ⟨β,_,Y,lev,_,ry,_,read⟩ := uniform_relative_jensen ZV t.transitive (t.real ZV)
  exact ⟨v,r,g,hr,hg,x,hx,nl,miss,β,Y.val,lev,ry,(read x.val.val out).mp od⟩

#print axioms definedOn_image
#print axioms uniform_relative_jensen
#print axioms gap_has_outer_jensen
end UltimateL.Intro.RankMarker
