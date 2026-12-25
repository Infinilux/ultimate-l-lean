import UltimateL_WoodinKWStage

/-! Extend an *arbitrary given* realized bounded Lévy generic, capturing
a new prescribed real, above any requested bound. This concerns actual
restrictions of filters, not independent forcing-equivalent extensions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1290000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)
include real birth
open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

include small

theorem gh_kw_stretch {v α K₀ Q T : N.Domain} {U : N.Domain → Prop}
    (hw : N.IsOmega v) (stage : GhKWStage C e (Ω:=Ω) v α K₀ Q T U)
    {x : M.Domain} (xr : M.mem x R) {a : N.Domain} (low : M.mem (e.map a) Ω) :
    ∃ β K₁ P S G, N.mem α β ∧ N.mem a β ∧ GhKWStage C e (Ω:=Ω) v β K₁ P S G ∧
      (∀ q,U q ↔ N.mem q Q ∧ G q) ∧
      ∃ l : FullMap (extension_l N W P S P G) M,
        (∀ a y,Gval_d N P S P G a y → l.map y = e.map a) ∧ ∃ t, l.map t=x := by
  have base := stage.levy
  have gu := stage.generic
  have L := Levy.poset W base
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr
    (small.one.1.mem stage.cut)
  obtain ⟨μ,cm,am,lm,mt⟩ := gh_kw_power_step Z C e small hw stage.cut low
  obtain ⟨F,filter⟩ := gh_kw_filter_value C e L gu stage.inside
  have sz := gh_kw_levy_bound C hw base cm (cm.1.1.transitive α am)
  obtain ⟨κ,card,mk,lt,j,jg,D,O,G,sp,rd,ord,g,k,fix,t,tx⟩ :=
    gh_kw_refactor Z C e small real birth hw xr L gu filter sz mt
  obtain ⟨β,ob,succ⟩ := KP.ordinal_successor_l (ZF.modelsKP W) card.1.1
  have lowβ := gh_kw_low_successor Z C e small ob succ lt
  have ak := card.1.1.transitive μ mk α am
  have bk := ob.transitive κ succ.predecessor_mem
  have ab := bk α ak
  obtain ⟨K₁,P,S,high⟩ := levy_exists W v β
  let E := extension_l N W Q T Q U
  have we := preserves_zf_l L W gu
  obtain ⟨B,J₁,tail,H,hg,iso⟩ := gh_kw_tail_push we C j base high hw ob card succ
    (card.1.1.transitive α ak) sp rd ord g
  obtain ⟨V,vg,restrict,i,vals,comparison⟩ := join_checked_tail C base high gu j jg tail hg
    oa (ob.transitive α ab) hw
  obtain ⟨φ,mem,inj,onto,over⟩ := comparison.trans_l iso.symm_l
  let A := extension_l N W P S P V
  let B' := extension_l E we D O D G
  let u : FullMap A B' := ⟨φ,inj,gh_kw_iso_full mem onto⟩
  have old a : Gval_d N P S P V a (i.map (j.map a)) := by
    obtain ⟨q,τ,ug,ch,val⟩ := jg a
    exact ⟨q,τ,((restrict q).mp ug).2,ch,vals _ _ val⟩
  have fix' (a : N.Domain) (y : A.Domain) (ay : Gval_d N P S P V a y) :
      (u.composed k).map y = e.map a :=
    fix a (φ y) ((over (j.map a) y).mp ((old a).unique_l (Levy.poset W high) W vg ay))
  obtain ⟨z,hz⟩ := onto t
  exact ⟨β,K₁,P,S,V,ab,bk a (card.1.1.transitive μ mk a lm),
    ⟨lowβ,high,vg,u.composed k,fix'⟩,restrict,u.composed k,fix',z,(congrArg k.map hz).trans tx⟩

#print axioms gh_kw_stretch
end UltimateL.Intro.RankMarker
