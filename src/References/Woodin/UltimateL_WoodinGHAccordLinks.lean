import UltimateL_WoodinGHAccordLeg
import UltimateL_WoodinGHAccordSync

/-! The graph contains precisely the actual critical legs. All countable codes and the next positions lie in the prescribed domains. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)

variable {u₁ u₂ r' i' j' a₁ B₁ s₁ κ₁ κ₂ τ₁ τ₂ γ₁ γ₂ Z' : M.Domain}

variable (hart : M.IsHartogsNumber J Ω w)
  (edges : ∀ p, M.mem p H → ∀ d, M.mem d H → ∀ u, M.mem u H → ∀ i, M.mem i Ω →
    (GhAccordEdge (M:=M) E p d u i ↔ GhAccordLink Z (ghAccordPattern φ cl) H w p d u i))

include Z in
set_option maxHeartbeats 4600000 in
theorem gh_accord_graph (H w Ω : M.Domain) :
    ∃ E, ∀ p, M.mem p H → ∀ d, M.mem d H → ∀ u, M.mem u H → ∀ i, M.mem i Ω →
      (GhAccordEdge (M:=M) E p d u i ↔ GhAccordLink Z (ghAccordPattern φ cl) H w p d u i) := by
  let pat := ghAccordPattern φ cl
  obtainₛ P,prod := ⟪H × H⟫ using J
  obtainₛ Q,prod' := ⟪H × Ω⟫ using J
  obtainₛ W,un := ⟪P ∪ Q⟫
  obtainₛ E,_rel,read := ⟪b,c ∈ W | ∃ p d u i, kpair0_sat_l(b,p,d) ∧ kpair0_sat_l(c,u,i) ∧
    GhAccordLink[pat] (H,w,p,d,u,i)⟫ using J
  refine ⟨E,?_⟩
  intro p ph d dh u uh i io
  constructor
  · rintro ⟨b,c,pd,ui,bc⟩
    obtain ⟨_,_,p',d',v,j,pd',vj,link⟩ := (read b c).mp bc
    obtain ⟨rfl,rfl⟩ := J.injective pd pd'
    obtain ⟨rfl,rfl⟩ := J.injective ui vj
    exact link
  intro link
  obtain ⟨b,pd⟩ := J.total p d
  obtain ⟨c,ui⟩ := J.total u i
  exact ⟨b,c,pd,ui,(read b c).mpr ⟨(un b).mpr (.inl ((prod b).mpr ⟨p,ph,d,dh,pd⟩)),
    (un c).mpr (.inr ((prod' c).mpr ⟨u,uh,i,io,ui⟩)),p,d,u,i,pd,ui,link⟩⟩

include dc real hc hart edges in
set_option maxHeartbeats 4000000 in
theorem gh_accord_encode (ph : M.mem p H) (dh : M.mem d H)
    (state : GhAccordState (M:=M) p x a B r κ)
    (leg : GhCriticalLeg Z φ w x r a B κ d A N s h τ Y) :
    ∃ i u, M.mem i Ω ∧ M.mem u H ∧ GhAccordEdge (M:=M) E p d u i ∧
      GhAccordState (M:=M) u x A N s τ := by
  have code := (gh_accord_leg Z hc φ cl).mpr leg
  obtain ⟨ah,_,_,_,nh,_,ar,pt,_,first,_⟩ := code
  have tr := gh_hc_space_transitive hc
  have sh := tr N nh s pt.1
  have th := tr N nh τ first.1
  obtain ⟨i,oi,ih,pair⟩ := gh_critical_pair Z dc real hc ar.2.2.2.1 first.2.1 sh th
  have io := (hart.2 i oi).mpr ((gh_hc_space_ord Z real.1 hc oi).mp ih)
  obtain ⟨u,uh,next⟩ := gh_accord_state Z (gh_hc_space_closed Z dc real hc)
    (tr N nh x pt.2.1) ah nh sh th
  exact ⟨i,u,io,uh,(edges p ph d dh u uh i io).mpr
    ⟨x,a,B,r,κ,A,N,s,h,τ,Y,state,next,(gh_accord_leg Z hc φ cl).mpr leg,
      gh_pair_cert_ambient Z pair⟩,next⟩

include hc edges in
theorem gh_accord_decode (ph : M.mem p H) (dh : M.mem d H) (uh : M.mem u H) (io : M.mem i Ω)
    (state : GhAccordState (M:=M) p x a B r κ) (edge : GhAccordEdge (M:=M) E p d u i) :
    ∃ A N s h τ Y, GhAccordState (M:=M) u x A N s τ ∧
      GhCriticalLeg Z φ w x r a B κ d A N s h τ Y ∧ Oc_pair_d J s τ i := by
  obtain ⟨y,b,C,t,γ,A,N,s,h,τ,Y,src,dst,leg,pair⟩ := (edges p ph d dh u uh i io).mp edge
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_accord_unique Z state src
  exact ⟨A,N,s,h,τ,Y,dst,(gh_accord_leg Z hc φ cl).mp leg,pair⟩

#print axioms gh_accord_graph
#print axioms gh_accord_encode
#print axioms gh_accord_decode
end UltimateL.Intro.RankMarker
