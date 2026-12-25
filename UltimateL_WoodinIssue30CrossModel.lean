import UltimateL_WoodinIssue30CrossLanguage
import UltimateL_WoodinIssue30TripleHulls
/-!
# Issue 30: exact cross-ground re-separation for arbitrary models

A simultaneous three-model hull removes external countability. Both
lower maps remain full. Commutation at the old D identifies the
returned subset in the original right-hand ground, even if the
ambient structures are externally ill founded.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}} {C : B.Models ZFC} {ZN : N.Models ZF}
  {d : FullMap M N} {e : FullMap B N} {ψ : Rt_form_m 4}
  {w L S R P V : M.Domain} {v T W Q A U : B.Domain}
local_alias "ZB" => ZFC.models_zf_l C
local_alias "τ" => issue30FiniteSchema ψ
local_alias "addr" => issue30AddressSchema τ
local_alias "σ" => issue30PointedSchema τ
local_alias "mark" => issue30MarkSchema
local_alias "virt" => issue30VirtualSchema
local_alias "original" => issue30PositionSchema mark addr
local_alias "target" => issue30PositionSchema virt addr
variable {p x f g X ξ D : M.Domain} {r δ : B.Domain}
variable {x' f' g' Y F : B.Domain}


set_option maxHeartbeats 5200000 in
theorem issue30_cross_model (pr : d.map p = e.map r) (place : d.map ξ = e.map δ)
    (xx : d.map x = e.map x') (ff : d.map f = e.map f') (gg : d.map g = e.map g')
    (left : Issue30TreeBase Z w L S)
    (right : Issue30TreeBase ZB v T W)
    (real : Baire_d I w R) (actual : Baire_d (kp_pair_l (ZF.modelsKP ZB)) v Q)
    (common : d.map R = e.map Q)
    {J Y : N.Domain} (lift : Issue30LetterLift ZN (d.map w) (d.map S) (e.map W) J Y)
    (psi : Issue30Psi Z σ original p S x f g ξ D) :
    ∃ F, e.map F = d.map D ∧ Issue30Psi ZB σ target r W x' f' g' δ F := by
  let a n := [w,L,S,R,p,x,f,g,ξ,D].getD n w
  let c n := [v,T,W,Q,r,x',f',g',δ].getD n v
  let m n := [J,Y].getD n J
  obtain ⟨A,E,H,ZA,CE,ZH,count,j,l,i,h,u,elA,elE,elH,inj,sq,sq',ma,mc,mm⟩ :=
    issue30_triple_hulls Z C ZN d e a c m
  obtain ⟨w₀,ha0⟩ := ma 0
  change i w₀ = w at ha0
  obtain ⟨L₀,ha1⟩ := ma 1
  change i L₀ = L at ha1
  obtain ⟨S₀,ha2⟩ := ma 2
  change i S₀ = S at ha2
  obtain ⟨R₀,ha3⟩ := ma 3
  change i R₀ = R at ha3
  obtain ⟨p₀,ha4⟩ := ma 4
  change i p₀ = p at ha4
  obtain ⟨x₀,ha5⟩ := ma 5
  change i x₀ = x at ha5
  obtain ⟨f₀,ha6⟩ := ma 6
  change i f₀ = f at ha6
  obtain ⟨g₀,ha7⟩ := ma 7
  change i g₀ = g at ha7
  obtain ⟨ξ₀,ha8⟩ := ma 8
  change i ξ₀ = ξ at ha8
  obtain ⟨D₀,ha9⟩ := ma 9
  change i D₀ = D at ha9
  obtain ⟨v₀,hc0⟩ := mc 0
  change h v₀ = v at hc0
  obtain ⟨T₀,hc1⟩ := mc 1
  change h T₀ = T at hc1
  obtain ⟨W₀,hc2⟩ := mc 2
  change h W₀ = W at hc2
  obtain ⟨Q₀,hc3⟩ := mc 3
  change h Q₀ = Q at hc3
  obtain ⟨r₀,hc4⟩ := mc 4
  change h r₀ = r at hc4
  obtain ⟨x'₀,hc5⟩ := mc 5
  change h x'₀ = x' at hc5
  obtain ⟨f'₀,hc6⟩ := mc 6
  change h f'₀ = f' at hc6
  obtain ⟨g'₀,hc7⟩ := mc 7
  change h g'₀ = g' at hc7
  obtain ⟨δ₀,hc8⟩ := mc 8
  change h δ₀ = δ at hc8
  obtain ⟨J₀,hm0⟩ := mm 0
  change u J₀ = J at hm0
  obtain ⟨Y₀,hm1⟩ := mm 1
  change u Y₀ = Y at hm1
  let ZE := ZFC.models_zf_l CE
  have meet {z : A.Domain} {t : E.Domain} (eq : d.map (i z) = e.map (h t)) : j.map z = l.map t :=
    inj ((sq z).trans (eq.trans (sq' t).symm))
  have hp : j.map p₀ = l.map r₀ := meet (by rw [ha4,hc4,pr])
  have hd : j.map ξ₀ = l.map δ₀ := meet (by rw [ha8,hc8,place])
  have hx : j.map x₀ = l.map x'₀ := meet (by rw [ha5,hc5,xx])
  have hf : j.map f₀ = l.map f'₀ := meet (by rw [ha6,hc6,ff])
  have hg : j.map g₀ = l.map g'₀ := meet (by rw [ha7,hc7,gg])
  have hR : j.map R₀ = l.map Q₀ := meet (by rw [ha3,hc3,common])
  have lhs := (issue30_real_tree_elementary ZA Z elA w₀ L₀ S₀ R₀).mpr (by
    rw [ha0,ha1,ha2,ha3]; exact ⟨left,real⟩)
  have rhs := (issue30_real_tree_elementary ZE ZB elE v₀ T₀ W₀ Q₀).mpr (by
    rw [hc0,hc1,hc2,hc3]; exact ⟨right,actual⟩)
  have code := (issue30_lift_elementary ZH ZN elH (j.map w₀) (j.map S₀) (l.map W₀) J₀ Y₀).mpr (by
    rw [sq,sq,sq',ha0,ha2,hc2,hm0,hm1]; exact lift)
  have test := (issue30_psi_elementary ZA Z elA σ original p₀ S₀ x₀ f₀ g₀ ξ₀ D₀).mpr (by
    rw [ha4,ha2,ha5,ha6,ha7,ha8,ha9]; exact psi)
  obtain ⟨F,eq,returned⟩ := issue30_cross_countable (C:=CE) count hp hd hx hf hg
    lhs.1 rhs.1 lhs.2 rhs.2 hR code test
  refine ⟨h F,?_,?_⟩
  · rw [← sq',eq,sq,ha9]
  · have up := (issue30_psi_elementary ZE ZB elE σ target r₀ W₀ x'₀ f'₀ g'₀ δ₀ F).mp returned
    rw [hc4,hc2,hc5,hc6,hc7,hc8] at up
    exact up

#print axioms issue30_cross_model
end UltimateL.Intro.WeakCollapse
