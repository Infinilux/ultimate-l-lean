import UltimateL_WoodinGHAccordLinks

/-! After both sources are fixed, synchronize (s,τ); then, after both first arrows are fixed, synchronize (t,γ) above an arbitrary new challenge. -/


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

def GhAccordRun (w x y r a B b C κ : M.Domain) : Prop :=
  ∀ d, Kh_counted_d w d →
    ∃ V s τ A N h Y A' N' h' Y', Kh_counted_d w V ∧ M.TransitiveSet V ∧ M.mem d V ∧
      GhCriticalLeg Z φ w x r a B κ V A N s h τ Y ∧
      GhCriticalLeg Z φ w y r b C κ V A' N' s h' τ Y' ∧
      ∀ g, Kh_counted_d w g →
        ∃ W t γ L T k G L' T' k' G', Kh_counted_d w W ∧ M.TransitiveSet W ∧ M.mem g W ∧
          GhCriticalLeg Z φ w x s A N τ W L T t k γ G ∧
          GhCriticalLeg Z φ w y s A' N' τ W L' T' t k' γ G'

include dc real hc hart edges in
theorem gh_accord_live (ph : M.mem p H) (state : GhAccordState (M:=M) p x a B r κ)
    (run : GhCriticalRun Z φ w x r a B κ) : GhAccordLive (M:=M) H Ω E p := by
  intro d dh
  obtain ⟨A,N,s,h,τ,Y,leg,more⟩ := run d ((hc d).mp dh)
  obtain ⟨i,u,io,uh,move,next⟩ := gh_accord_encode Z dc real hc φ cl hart edges ph dh state leg
  refine ⟨i,u,io,uh,move,?_⟩
  intro g gh
  obtain ⟨L,T,t,k,γ,G,leg'⟩ := more g ((hc g).mp gh)
  obtain ⟨j,v,jo,vh,reply,_⟩ := gh_accord_encode Z dc real hc φ cl hart edges uh gh next leg'
  exact ⟨j,v,jo,vh,reply⟩

include hc edges in
set_option maxHeartbeats 4700000 in
theorem gh_accord_run (ph : M.mem p H) (p'h : M.mem p' H)
    (one : GhAccordState (M:=M) p x a B r κ) (two : GhAccordState (M:=M) p' y b C r κ)
    (both : GhAccordTwice (M:=M) H Ω E p p') : GhAccordRun Z φ w x y r a B b C κ := by
  intro d dh
  obtain ⟨V,i,u,v,vh,tv,dv,io,uh,v'h,step,step',rest⟩ := both d ((hc d).mpr dh)
  obtain ⟨A,N,s,h,τ,Y,next,leg,ia⟩ := gh_accord_decode Z hc φ cl edges ph vh uh io one step
  obtain ⟨A',N',s',h',τ',Y',next',leg',ib⟩ := gh_accord_decode Z hc φ cl edges p'h vh v'h io two step'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z ia ib
  refine ⟨V,s,τ,A,N,h,Y,A',N',h',Y',(hc V).mp vh,tv,dv,leg,leg',?_⟩
  intro g gh
  obtain ⟨W,j,l,m,wh,tw,gw,jo,lh,mh,reply,reply'⟩ := rest g ((hc g).mpr gh)
  obtain ⟨L,T,t,k,γ,G,_,back,ja⟩ := gh_accord_decode Z hc φ cl edges uh wh lh jo next reply
  obtain ⟨L',T',t',k',γ',G',_,back',jb⟩ := gh_accord_decode Z hc φ cl edges v'h wh mh jo next' reply'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z ja jb
  exact ⟨W,t,γ,L,T,k,G,L',T',k',G',(hc W).mp wh,tw,gw,back,back'⟩

#print axioms gh_accord_live
#print axioms gh_accord_run
end UltimateL.Intro.RankMarker
