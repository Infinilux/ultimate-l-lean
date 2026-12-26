import UltimateL_BoundedLevyRows
import UltimateL_WoodinOrdinaryBoundedSigns

/-! The two separately obtained trees can actually be placed in the
same one of their bounded stages. Their images agree as *sets of nodes*,
not just on the old reals: every finite word belongs to the checked
ground finite-word space. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
section Raise
variable {N : Structure.{v}} (ZN : N.Models ZF)
variable {w α β K₁ P₁ U₁ K₂ P₂ U₂ F : M.Domain} {G : M.Domain → Prop}
  (l₁ : Levy Z w α K₁ P₁ U₁) (l₂ : Levy Z w β K₂ P₂ U₂)
local_alias "G₁" => (fun p => M.mem p P₁ ∧ G p)
local_alias "G₂" => (fun p => M.mem p P₂ ∧ G p)
local_alias "D₁" => extension_l M Z P₁ U₁ P₁ G₁
local_alias "D₂" => extension_l M Z P₂ U₂ P₂ G₂

include ZN l₁ l₂ in
theorem raise_checked_tree (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (g₁ : Generic_d M P₁ U₁ P₁ G₁) (g₂ : Generic_d M P₂ U₂ P₂ G₂)
    (j₁ : FullMap M D₁) (j₂ : FullMap M D₂)
    (g₁j : ∀ x, Gval_d M P₁ U₁ P₁ G₁ x (j₁.map x))
    (g₂j : ∀ x, Gval_d M P₂ U₂ P₂ G₂ x (j₂.map x))
    (i₁ : FullMap D₁ N) (i₂ : FullMap D₂ N)
    (square : ∀ x, i₁.map (j₁.map x) = i₂.map (j₂.map x))
    {T : D₁.Domain} (tr : Tree_d (j₁.map F) T) :
    ∃ S : D₂.Domain, Tree_d (j₂.map F) S ∧ i₂.map S = i₁.map T := by
  obtain ⟨H,reg,edge⟩ := initial_embedding C l₁ l₂ oa ab hw
  have inc {p} (hp : M.mem p P₁) := (reg.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  have eq : Pull_generic_d M H G₂ = G₁ := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,e⟩ := (edge p q).mp pq; ⟨hp,e.symm ▸ gq.2⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,inc hp,gp⟩⟩
  have lift := stage_extension_l (Levy.poset Z l₁) (Levy.poset Z l₂) Z reg g₂ (eq.symm ▸ g₁.inhabited)
  rw [eq] at lift
  obtain ⟨f,val,full,ij⟩ := lift
  let i : FullMap D₁ D₂ := ⟨f,ij,full⟩
  have comp (x : M.Domain) : i.map (j₁.map x) = j₂.map x := by
    obtain ⟨p,τ,gp,ck,vt⟩ := g₁j x
    have high : Gval_d M P₂ U₂ P₂ G₂ x (i.map (j₁.map x)) :=
      ⟨p,τ,⟨inc gp.1,gp.2⟩,ck,val _ τ τ vt (nmap_identity_l Z (fun p q => (edge p q).trans
        (and_congr_right fun _ => eq_comm)) (qval_name_l vt))⟩
    exact high.unique_l (Levy.poset Z l₂) Z g₂ (g₂j x)
  refine ⟨i.map T,comp F ▸ image_tree_l i.map i.inj i.full tr,?_⟩
  apply ZN.1.eq_of_same_members
  intro q
  have agree v (vT : D₁.mem v T) : i₂.map (i.map v) = i₁.map v := by
    obtain ⟨x,_,rfl⟩ := (j₁.full F v).mp (tr.1 v vT)
    rw [comp,square]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := (i₂.full (i.map T) q).mp h
    obtain ⟨v,hv,rfl⟩ := (i.full T v).mp hv
    exact (agree v (i.mem.mp hv)).symm ▸ i₁.mem.mpr (i.mem.mp hv)
  · intro h
    obtain ⟨v,hv,rfl⟩ := (i₁.full T q).mp h
    exact (agree v hv) ▸ i₂.mem.mpr (i.mem.mpr hv)
end Raise


section Common
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
  (high : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "O" => Levy.poset Z high
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ x, Gval_d M P U P G x (e.map x))

include ground in
/-- A single proper initial stage carries *both* trees of the UB pair.
Their projections in the full ordinary collapse give precisely the set
and its complement on all reals; no representation, captured name or
stationary-tower hypothesis is assumed. -/
theorem ordinary_common_bounded_pair
    (pc : Wd_proper_d I) (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) {r a : E.Domain} (real : Baire_d J (e.map w) r)
    (sub : E.MemberSubset a r) (ub : UniversalBaire (M := E) (e.map w) r a) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z w α K₀ P₀ U₀ ∧
        let H := fun p => M.mem p P₀ ∧ G p
        let D := extension_l M Z P₀ U₀ P₀ H
        Generic_d M P₀ U₀ P₀ H ∧ ∃ (j : FullMap M D) (i : FullMap D E),
          (∀ t, Gval_d M P₀ U₀ P₀ H t (j.map t)) ∧ (∀ t, i.map (j.map t) = e.map t) ∧
          ∃ T S, Tree_d (j.map F) T ∧ Tree_d (j.map F) S ∧
            ∀ x, Fn0_d (e.map w) (e.map w) x →
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map T) x ↔ E.mem x a) ∧
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map S) x ↔ ¬ E.mem x a) := by
  obtain ⟨Ω,Q,F,ord,pair,ws,both⟩ := ordinary_bounded_signed_projections C high g e ground pc hw wδ reg sl real sub ub
  obtain ⟨α,aδ,K₁,P₁,U₁,l₁,g₁,j₁,i₁,gr₁,sq₁,T,tT,yes⟩ := both true
  obtain ⟨β,bδ,K₂,P₂,U₂,l₂,g₂,j₂,i₂,gr₂,sq₂,S,tS,no⟩ := both false
  have oa := sl.1.1.mem aδ
  have ob := sl.1.1.mem bδ
  refine ⟨Ω,Q,F,ord,pair,ws,?_⟩
  by_cases ab : M.MemberSubset α β
  · obtain ⟨T',tr,eq⟩ := raise_checked_tree C ZE l₁ l₂ hw oa ab g₁ g₂ j₁ j₂ gr₁ gr₂ i₁ i₂
      (fun x => (sq₁ x).trans (sq₂ x).symm) tT
    refine ⟨β,bδ,K₂,P₂,U₂,l₂,g₂,j₂,i₂,gr₂,sq₂,T',S,tr,tS,fun x fx => ?_⟩
    rw [eq]
    exact ⟨yes x fx,no x fx⟩
  · have ba : M.MemberSubset β α := by
      rcases oa.trichotomy Z.1 ob (KP.difference_exists_d (ZF.modelsKP Z))
          (KP.intersection_exists_d (ZF.modelsKP Z) α β) with heq | hab | hba
      · exact fun x h => (heq x).mpr h
      · exact (ab (ob.transitive.memberSubset hab)).elim
      · exact oa.transitive.memberSubset hba
    obtain ⟨S',tr,eq⟩ := raise_checked_tree C ZE l₂ l₁ hw ob ba g₂ g₁ j₂ j₁ gr₂ gr₁ i₂ i₁
      (fun x => (sq₂ x).trans (sq₁ x).symm) tS
    refine ⟨α,aδ,K₁,P₁,U₁,l₁,g₁,j₁,i₁,gr₁,sq₁,T,S',tT,tr,fun x fx => ?_⟩
    rw [eq]
    exact ⟨yes x fx,no x fx⟩
end Common

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
