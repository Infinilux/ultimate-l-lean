import UltimateL_WoodinIssue30ClashQuestion
/-!
# The full signed layer and the checked trees cannot disagree in W[H]

The new real is internal to R*, not required to be in W. Both
comparisons pass through the same factor point z.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)


variable {R' A' B' Y' D' T' S' : F.W.Domain}
set_option maxHeartbeats 1700000 in
theorem factor_clash {O : Structure.{0}} (zo : O.Models ZF)
    (nw : F.W.IsOmega F.n) (d : FullMap O F.N) (i : FullMap F.W O) (U : O.Domain)
    (base : ∀ a, d.map (i.map a) = F.u.map a) (eqQ : d.map U = F.v.map F.Q)
    (l : List Request)
    (works : ∀ A : Diagram, Admits A l → Input ψ A → FiniteShell.Output ψ A)
    (pair : GroundPair zW F.n R' A' B' Y' D' T' S')
    (ex : Issue30Exact (issue30VirtualReadSchema ψ) (args5 q) F.n A')
    (bit : Bool) :
    ¬ Clash zo ψ l bit (q.map i.map) (i.map F.n) U
      (i.map Y') (i.map D') (i.map (side bit T' S')) := by
  rintro ⟨x,hx,path,bad⟩
  have here : F.N.mem (d.map x) (F.v.map F.Q) := eqQ ▸ d.mem.mpr hx
  obtain ⟨z,hz,matchZ⟩ := (F.v.full _ _).mp here
  have ask := F.compare_factor_real ψ q zo nw d i.map U base eqQ l works
    matchZ.symm (!bit) bad
  have prod := image_product_l (hEN:=zo.1) (hPN:=KP.exists_pair (ZF.modelsKP zo))
    i.map i.inj i.full pair.2.1
  have out := Tp_projection_d.image_l zo zN d.map d.inj d.full prod path
  rw [base,base,base,base,←matchZ] at out
  have clash := (F.factor_bit pair ex bit hz out).symm.trans ask
  cases bit <;> simp at clash

theorem pull_pair (C : M.Models ZFC) (a : Packet M)
    (align : q.map F.π = a.map F.μ)
    {R₀ A₀ B₀ Y₀ D₀ T₀ S₀ : M.Domain}
    (er : F.π R' = F.μ R₀) (ea : F.π A' = F.μ A₀)
    (eb : F.π B' = F.μ B₀) (ey : F.π Y' = F.μ Y₀)
    (ed : F.π D' = F.μ D₀) (et : F.π T' = F.μ T₀) (es : F.π S' = F.μ S₀)
    (pair : GroundPair Z w R₀ A₀ B₀ Y₀ D₀ T₀ S₀)
    (ex : Issue30Exact (issue30VirtualReadSchema ψ) (args5 a) w A₀) :
    GroundPair zW F.n R' A' B' Y' D' T' S' ∧
      Issue30Exact (issue30VirtualReadSchema ψ) (args5 q) F.n A' := by
  refine ⟨(image_ground_pair F.cw F.cn F.ground).mpr ?_,(image_exact F.cw F.cn F.ground).mpr ?_⟩
  · rw [F.omega,er,ea,eb,ey,ed,et,es]
    exact (image_ground_pair C F.cn F.diag).mp pair
  · rw [F.omega,ea,shuffle,align,←shuffle]
    exact (image_exact C F.cn F.diag).mp ex

end TwinGround
#print axioms TwinGround.factor_clash
#print axioms TwinGround.pull_pair
end UltimateL.Intro.WeakCollapse.Steel66
