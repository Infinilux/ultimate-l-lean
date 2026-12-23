import UltimateL_WoodinGHProgramGraph

/-! Verify the row equations directly from the disjoint instructions. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)

variable {P a b t u : M.Domain} (tags : GhTags (M := M) R a b t u)
    (responses : GhResponses (M := M) ω R P)

variable (prog : GhPrograms Z ω R θ F P a b t u U)

include real tags prog in
theorem gh_program_add (p x : M.Domain) (pr : M.mem p R) (xr : M.mem x R) :
    ∃ q, M.mem q R ∧ ∀ y, M.mem y R → (Rd_entry_d q y U ↔ y = x ∨ Rd_entry_d p y U) := by
  obtain ⟨q,qr,h⟩ := gh_tag_pair Z real tags.ar xr pr
  refine ⟨q,qr,fun y yr => (prog q y qr yr).trans ⟨?_,?_⟩⟩
  · rintro (⟨_,_,k⟩ | ⟨s,_,go,sy⟩)
    · exact .inl (gh_tag_pair_eq Z real.1 k h).2.1
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨_,_,_,_,k,_⟩|⟨_,_,k,_⟩
    · exact .inr ((gh_tag_pair_eq Z real.1 k h).2.2 ▸ sy)
    · exact (gh_tag_ne Z real.1 tags.ab h k).elim
    · exact (tags.at' (gh_tag_pair_eq Z real.1 h k).1).elim
    · exact (gh_tag_ne Z real.1 tags.au h k).elim
  · rintro (rfl|py)
    · exact .inl ⟨p,pr,h⟩
    · exact .inr ⟨p,pr,.inl ⟨x,xr,h⟩,py⟩

include real tags responses prog in
theorem gh_program_collect (f : M.Domain) (map : Map (M := M) ω R f) :
    ∃ s, M.mem s R ∧ ∀ y, M.mem y R → (Rd_entry_d s y U ↔
      ∃ q, M.mem q R ∧ ∃ p, M.mem p R ∧ Rd_entry_d q p f ∧ Rd_entry_d p y U) := by
  obtain ⟨c,cr,run⟩ := responses f map
  obtain ⟨s,sr,h⟩ := gh_split_pair Z real tags.br cr
  refine ⟨s,sr,fun y yr => (prog s y sr yr).trans ⟨?_,?_⟩⟩
  · rintro (⟨_,_,k⟩ | ⟨p,pr,go,py⟩)
    · exact (gh_tag_ne Z real.1 tags.ab k h).elim
    rcases go with ⟨_,_,k⟩|⟨_,_,k,q,qr,g⟩|⟨_,_,_,_,k,_⟩|⟨_,_,k,_⟩
    · exact (gh_tag_ne Z real.1 tags.ab k h).elim
    · obtain rfl := (gh_split_eq Z real.1 k h).2
      exact ⟨q,qr,p,pr,(run q p qr pr).mp g,py⟩
    · exact (gh_tag_ne Z real.1 (Ne.symm tags.bt) k h).elim
    · exact (tags.bu (gh_split_eq Z real.1 h k).1).elim
  · rintro ⟨q,qr,p,pr,qp,py⟩
    exact .inr ⟨p,pr,.inr (.inl ⟨c,cr,h,q,qr,(run q p qr pr).mpr qp⟩),py⟩

include real tags prog in
theorem gh_program_final {c} (cr : M.mem c R) :
    ∃ s, M.mem s R ∧ ∀ y, M.mem y R → (Rd_entry_d s y U ↔
      ∃ i, M.mem i θ ∧ ∃ p, M.mem p R ∧ GhReply Z ω R F P t c i p ∧ Rd_entry_d p y U) := by
  obtain ⟨s,sr,h⟩ := gh_split_pair Z real tags.ur cr
  refine ⟨s,sr,fun y yr => (prog s y sr yr).trans ⟨?_,?_⟩⟩
  · rintro (⟨_,_,k⟩|⟨p,pr,go,py⟩)
    · exact (gh_tag_ne Z real.1 tags.au k h).elim
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨_,_,_,_,k,_⟩|⟨_,_,k,i,it,g⟩
    · exact (gh_tag_ne Z real.1 tags.au k h).elim
    · exact (tags.bu (gh_split_eq Z real.1 k h).1).elim
    · exact (gh_tag_ne Z real.1 tags.tu k h).elim
    · obtain rfl := (gh_split_eq Z real.1 k h).2
      exact ⟨i,it,p,pr,g,py⟩
  · rintro ⟨i,it,p,pr,g,py⟩
    exact .inr ⟨p,pr,.inr (.inr (.inr ⟨c,cr,h,i,it,g⟩)),py⟩

include real tags prog in
theorem gh_program_before (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j) {c x i r} (cr : M.mem c R) (xr : M.mem x R)
    (it : M.mem i θ) (xi : Rd_entry_d x i F) (rr : M.mem r R) (h : GhTagPair Z ω R t r c x)
    (y) (yr : M.mem y R) : Rd_entry_d r y U ↔
      ∃ j, M.mem j i ∧ ∃ q, M.mem q R ∧ GhReply Z ω R F P t c j q ∧ Rd_entry_d q y U := by
  refine (prog r y rr yr).trans ⟨?_,?_⟩
  · rintro (⟨_,_,k⟩|⟨p,pr,go,py⟩)
    · exact (tags.at' (gh_tag_pair_eq Z real.1 k h).1).elim
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨_,_,_,_,k,l,_,xl,j,jl,g⟩|⟨_,_,k,_⟩
    · exact (tags.at' (gh_tag_pair_eq Z real.1 k h).1).elim
    · exact (gh_tag_ne Z real.1 (Ne.symm tags.bt) h k).elim
    · obtain ⟨rfl,rfl⟩ := (gh_tag_pair_eq Z real.1 k h).2
      obtain rfl := fn _ _ _ xl xi
      exact ⟨j,jl,p,pr,g,py⟩
    · exact (gh_tag_ne Z real.1 tags.tu h k).elim
  · rintro ⟨j,ji,q,qr,g,qy⟩
    exact .inr ⟨q,qr,.inr (.inr (.inl ⟨c,cr,x,xr,h,i,it,xi,j,ji,g⟩)),qy⟩

#print axioms gh_program_add
#print axioms gh_program_collect
#print axioms gh_program_final
#print axioms gh_program_before
end UltimateL.Intro.RankMarker
