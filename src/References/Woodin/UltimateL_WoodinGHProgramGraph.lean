import UltimateL_WoodinGHProgramCodes

/-! Four instructions. Append a real to a row, collect a continuous
range, collect responses at earlier ranks, or collect all responses.
The graph uses the given norm and never the target subset. -/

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

set_predicate GhTagPair / ghTagPair_m (ω R a p x q) in M using Z :=
  ⟪∃ h ∈ R, GhSplit(ω,p,a,h) ∧ GhSplit(ω,h,x,q)⟫

set_predicate GhReply / ghReply_m (ω R F P t c i p) in M using Z :=
  ⟪∃ x ∈ R, rd_entry0_sat_l(x,i,F) ∧ ∃ r ∈ R, GhTagPair(ω,R,t,r,c,x) ∧ GhRun(P,c,r,p)⟫

set_predicate GhEmit / ghEmit_m (ω R a p y) in M using Z :=
  ⟪∃ q ∈ R, GhTagPair(ω,R,a,p,y,q)⟫

set_predicate GhGo / ghGo_m (ω R θ F P a b t u p q) in M using Z :=
  ⟪(∃ y ∈ R, GhTagPair(ω,R,a,p,y,q)) ∨
    (∃ c ∈ R, GhSplit(ω,p,b,c) ∧ ∃ x ∈ R, GhRun(P,c,x,q)) ∨
    (∃ c ∈ R, ∃ x ∈ R, GhTagPair(ω,R,t,p,c,x) ∧
      ∃ i ∈ θ, rd_entry0_sat_l(x,i,F) ∧ ∃ j ∈ i, GhReply(ω,R,F,P,t,c,j,q)) ∨
    (∃ c ∈ R, GhSplit(ω,p,u,c) ∧ ∃ i ∈ θ, GhReply(ω,R,F,P,t,c,i,q))⟫

def GhPrograms (ω R θ F P a b t u U : M.Domain) : Prop :=
  ∀ p y, M.mem p R → M.mem y R → (Rd_entry_d p y U ↔
    GhEmit Z ω R a p y ∨ ∃ q, M.mem q R ∧ GhGo Z ω R θ F P a b t u p q ∧ Rd_entry_d q y U)

theorem gh_programs (ω R θ F P a b t u : M.Domain) :
    ∃ U, GhPrograms Z ω R θ F P a b t u U := by
  obtainₛ D,_dr,d := ⟪p,y ∈ R | GhEmit(ω,R,a,p,y)⟫ using J
  obtainₛ E,_er,e := ⟪p,q ∈ R | GhGo(ω,R,θ,F,P,a,b,t,u,p,q)⟫ using J
  obtain ⟨U,h⟩ := gh_program_rows Z R D E
  refine ⟨U,fun p y pr yr => (h p y pr yr).trans (or_congr
    ⟨fun m => ((d p y).mp m).2.2,fun m => (d p y).mpr ⟨pr,yr,m⟩⟩ ?_)⟩
  exact ⟨fun ⟨q,qr,g,r⟩ => ⟨q,qr,((e p q).mp g).2.2,r⟩,
    fun ⟨q,qr,g,r⟩ => ⟨q,qr,(e p q).mpr ⟨pr,qr,g⟩,r⟩⟩

include real in
theorem gh_tag_pair {x q} (ar : M.mem a R) (xr : M.mem x R) (qr : M.mem q R) :
    ∃ p, M.mem p R ∧ GhTagPair Z ω R a p x q := by
  obtain ⟨h,hr,split⟩ := gh_split_pair Z real xr qr
  obtain ⟨p,pr,read⟩ := gh_split_pair Z real ar hr
  exact ⟨p,pr,h,hr,read,split⟩

theorem gh_tag_pair_eq (hw : M.IsOmega ω) {p x q y s}
    (h : GhTagPair Z ω R a p x q) (k : GhTagPair Z ω R b p y s) :
    a = b ∧ x = y ∧ q = s := by
  obtain ⟨_,_,r,m⟩ := h
  obtain ⟨_,_,v,n⟩ := k
  obtain ⟨eq,rfl⟩ := gh_split_eq Z hw r v
  exact ⟨eq,gh_split_eq Z hw m n⟩

theorem gh_tag_ne (hw : M.IsOmega ω) {p x q y} (ne : a ≠ b)
    (h : GhTagPair Z ω R a p x q) (k : GhSplit Z ω p b y) : False := by
  obtain ⟨_,_,r,_⟩ := h
  exact ne (gh_split_eq Z hw r k).1

#print axioms gh_programs
#print axioms gh_tag_pair
#print axioms gh_tag_pair_eq
#print axioms gh_tag_ne
end UltimateL.Intro.RankMarker
