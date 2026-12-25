import UltimateL_WoodinKWCapture

/-! Re-factor the *actual* joint collapse over an already fixed
small generic. This step preserves the point and the original ground
simultaneously; it does not postulate agreement of two HOD models. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 930000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)
include real birth

include small

theorem gh_kw_refactor {x F : M.Domain} {Q T a v : N.Domain} {U : N.Domain → Prop}
    (hw : N.IsOmega v) (xr : M.mem x R) (L : Cond_order_d N Q T Q)
    (gu : Generic_d N Q T Q U) (filter : ∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y)
    (sz : N.CardinalLessOrEqual I Q a) (low : M.mem (e.map a) Ω) :
    let E := extension_l N W Q T Q U
    let W₁ := preserves_zf_l L W gu
    let I₁ := kp_pair_l (ZF.modelsKP W₁)
    ∃ κ, N.IsUncountableCardinal I v κ ∧ N.mem a κ ∧ M.mem (e.map κ) Ω ∧
      ∃ j : FullMap N E, (∀ a, Gval_d N Q T Q U a (j.map a)) ∧
      ∃ (D O : E.Domain) (G : E.Domain → Prop), Fseq_space_d I₁ (j.map v) (j.map κ) D ∧
        (∀ q r, Entry_d E q r O ↔ E.mem q D ∧ E.mem r D ∧ E.MemberSubset r q) ∧
        Cond_order_d E D O D ∧ Generic_d E D O D G ∧
        ∃ k : FullMap (extension_l E W₁ D O D G) M,
          (∀ a y, Gval_d E D O D G (j.map a) y → k.map y = e.map a) ∧
          ∃ t, k.map t = x := by
  have sub : M.MemberSubset F (e.map Q) := by
    intro y hy
    obtain ⟨q,uq,rfl⟩ := (filter y).mp hy
    exact e.mem.mpr (gu.proper q uq).1
  obtain ⟨v',κ,B,S,hv,card,ak,lt,sp,ord,read,H,gen,l,fix,t,Y,tx,YF⟩ :=
    gh_kw_capture Z C e small real birth xr sub sz low
  obtain rfl : v' = v := hv.eq_l W.1 hw
  let A := extension_l N W B S B H
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k,ck,kf,ki⟩ := check_map_l ord W gen bg
  have ground q := fix q (k q) ((gval_check_map_l ord W gen bg k ck q (k q)).mpr rfl)
  have eq : U = fun q => A.mem (k q) Y := by
    funext q
    apply propext
    rw [← l.mem,ground,YF,filter]
    exact ⟨fun uq => ⟨q,uq,rfl⟩,by rintro ⟨p,up,h⟩; exact e.inj h ▸ up⟩
  subst U
  have bd : A.MemberSubset Y (k Q) := by
    intro p py
    apply l.mem.mp
    rw [ground]
    exact sub _ (YF ▸ l.mem.mpr py)
  obtain ⟨c,hc,j,ij,fj,cj,_,_,D,O,G,space,order,op,g,i,_,_,sq,_,_,_,_,_,
    φ,mem,inj,onto,over,_⟩ := small_absorption_value_l C ord L hw card ak sp read sz gen bg
      k ki kf ck Y gu bd
  let E := extension_l N W Q T Q (fun q => A.mem (k q) Y)
  let B' := extension_l E (preserves_zf_l L W gu) D O D G
  let u : FullMap B' A := ⟨φ,inj,gh_kw_iso_full mem onto⟩
  obtain ⟨z,hz⟩ := onto t
  refine ⟨κ,card,ak,lt,⟨j,ij,fj⟩,fun q => (gval_check_map_l L W gu hc j cj q (j q)).mpr rfl,
    D,O,G,space,order,op,g,u.composed l,?_,z,(congrArg l.map hz).trans tx⟩
  intro q y val
  exact (congrArg l.map (((over (j q) y).mp val).symm.trans (sq q))).trans (ground q)

#print axioms gh_kw_refactor
end UltimateL.Intro.RankMarker
