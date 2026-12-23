import UltimateL_WoodinGHAccordReport

/-! Synchronize the two rounds with the correct quantifier order. The later challenge is chosen only after both first moves are fixed. -/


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

variable (rd : Rd_closed_d H) (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
  (cover : GhBallotFine Z D U H F) (ok : M.IsOrdinal κ) (ne : ∃ i, M.mem i κ)
  (project : GhAccordProject (M:=M) H κ E L)


variable (report : GhAccordReport Z H κ δ ζ E L q F T)

include chart cover project ok ne report in
theorem gh_accord_ready (bound : ∀ i, M.mem i κ → ∀ a, M.mem a δ →
    ∃ j, M.mem j ζ ∧ Oc_pair_d J i a j) (ph : M.mem p H)
    (live : GhAccordLive (M:=M) H κ E p) :
    ∀ d, M.mem d H → ∃ j, M.mem j ζ ∧ GhBallotOffer (M:=M) T p d j := by
  intro d dh
  obtain ⟨i,u,ik,uh,step,rest⟩ := live d dh
  have all c (ch : M.mem c H) : ∃ l, M.mem l κ ∧ GhBallotOffer (M:=M) L u c l := by
    obtain ⟨l,v,lk,vh,edge⟩ := rest c ch
    exact ⟨l,lk,(project u uh c ch l lk).mpr ⟨v,vh,edge⟩⟩
  obtain ⟨a,ae,rank⟩ := gh_ballot_rank Z chart cover ok ne all
  obtain ⟨j,jz,code⟩ := bound i ik a ae
  exact ⟨j,jz,(report p ph d dh j jz).mpr ⟨u,i,a,uh,ik,ae,step,rank,code⟩⟩

include fine chart cover project report in
theorem gh_accord_sync (ph : M.mem p H) (p'h : M.mem p' H)
    (agree : GhBallotTogether (M:=M) H ζ T p p') :
    GhAccordTwice (M:=M) H κ E p p' := by
  intro d dh
  obtain ⟨V,vh,j,jz,tv,dv,one,two⟩ := agree d dh
  obtain ⟨u,i,a,uh,ik,_,left,rk,code⟩ := (report p ph V vh j jz).mp one
  obtain ⟨v,i',a',v'h,_,_,right,rk',code'⟩ := (report p' p'h V vh j jz).mp two
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z code code'
  refine ⟨V,i,u,v,vh,tv,dv,ik,uh,v'h,left,right,?_⟩
  intro g gh
  obtain ⟨W,wh,l,lk,tw,gw,first,second⟩ := gh_ballot_agree Z fine chart cover rk rk' g gh
  obtain ⟨x,xh,edge⟩ := (project u uh W wh l lk).mp first
  obtain ⟨y,yh,edge'⟩ := (project v v'h W wh l lk).mp second
  exact ⟨W,l,x,y,wh,tw,gw,lk,xh,yh,edge,edge'⟩

include dc real hc fine ok ne in
theorem gh_accord_twice (Q E : M.Domain) :
    ∃ S, M.CardinalLessOrEqual J S w ∧
      ∀ p, M.mem p H → ∀ x, M.mem x R → ¬ M.mem x S → Rd_entry_d p x Q →
        GhAccordLive (M:=M) H κ E p →
        ∃ p' y, M.mem p' H ∧ M.mem y R ∧ y ≠ x ∧ Rd_entry_d p' y Q ∧
          GhAccordTwice (M:=M) H κ E p p' := by
  have rd := gh_hc_space_closed Z dc real hc
  obtain ⟨F,tab⟩ := gh_ballot_fine Z dc real hc fine
  obtain ⟨G,δ,q,quot⟩ := rq_ordinal_quotient_l Z real.1 dc ok ne fine.2.1 fine.2.2.1
  obtain ⟨ζ,oz,kz,bound⟩ := gh_accord_bound Z ok quot.ordinal
  obtain ⟨L,pr⟩ := gh_accord_project Z rd κ E
  obtain ⟨T,rep⟩ := gh_accord_report Z rd κ δ ζ E L q F
  obtain ⟨S,sw,hit⟩ := gh_ballot_collision Z dc real hc fine oz ⟨κ,kz⟩ H Q T
  refine ⟨S,sw,?_⟩
  intro p ph x xr out px live
  have ready := gh_accord_ready Z quot tab ok ne pr rep bound ph live
  obtain ⟨p',p'h,y,yr,neq,py,agree⟩ := hit p ph x xr out px ready
  exact ⟨p',y,p'h,yr,neq,py,gh_accord_sync Z fine quot tab pr rep ph p'h agree⟩

#print axioms gh_accord_ready
#print axioms gh_accord_sync
#print axioms gh_accord_twice
end UltimateL.Intro.RankMarker
