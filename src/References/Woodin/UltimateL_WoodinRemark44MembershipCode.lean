import UltimateL_WoodinRemark44JensenCover
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite

/-! Encoding an actual real-surjected membership structure by one set
of reals. Equality of names and membership have distinct real tags. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

variable (J₀ : kpair_convention_l.Interpretation M) in
private set_predicate MembershipCodeRead_d / membershipCodeRead_m (R Y F J e b t) in M using J₀ :=
  ⟪∃ a ∈ R, ∃ c ∈ R, ∃ p ∈ R, ∃ q ∈ R, Rp_d(J,a,c,t) ∧ Rp_d(J,p,q,c) ∧
    ∃ x ∈ Y, ∃ y ∈ Y, rd_entry0_sat_l(p,x,F) ∧ rd_entry0_sat_l(q,y,F) ∧
      ((Formula.satisfies_extensionalEq_iff_eq(a,e) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
        (Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ x ∈ y))⟫

structure RealMembershipPresentation {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (ω R Y F B : M.Domain) : Prop where
  chart : M.IsSetFunctionFromTo I F R Y
  onto : M.IsSetSurjectiveOnto I F R Y
  subset : M.MemberSubset B R
  code : ∃ J e m, Npair_d I ω J ∧ M.mem e R ∧ M.mem m R ∧ e ≠ m ∧
    (∀ p q c t x y, M.mem c R → M.mem t R →
      Rp_d I J p q c → Rp_d I J e c t → M.PairMember I p x F → M.PairMember I q y F →
        (M.mem t B ↔ x = y)) ∧
    (∀ p q c t x y, M.mem c R → M.mem t R →
      Rp_d I J p q c → Rp_d I J m c t → M.PairMember I p x F → M.PairMember I q y F →
        (M.mem t B ↔ M.mem x y))

/-- An internal real chart gives a single actual subset of reals coding
the whole equality and membership relations on its names. -/
theorem real_membership_presentation_exists {ω R Y F : M.Domain}
    (real : Baire_d I ω R)
    (fF : M.IsSetFunctionFromTo I F R Y) (fO : M.IsSetSurjectiveOnto I F R Y) :
    ∃ B, RealMembershipPresentation I ω R Y F B := by
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtain ⟨e,eR,m,mR,ne⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtainₛ B, hB := ⟪t ∈ R | membershipCodeRead_sat_l(R,Y,F,J,e,m,t)⟫ using I
  have read {a p q c t x y : M.Domain} (aR : M.mem a R) (cR : M.mem c R) (tR : M.mem t R)
      (pq : Rp_d I J p q c) (act : Rp_d I J a c t) (px : M.PairMember I p x F)
      (qy : M.PairMember I q y F) :
      M.mem t B ↔ (a = e ∧ x = y) ∨ (a = m ∧ M.mem x y) := by
    have pR := fF.input_mem_of_pairMember px
    have qR := fF.input_mem_of_pairMember qy
    have xY := fF.output_mem_of_pairMember px
    have yY := fF.output_mem_of_pairMember qy
    constructor
    · intro ht
      obtain ⟨_,a',a'R,c',c'R,p',p'R,q',q'R,ac',pq',x',_,y',_,px',qy',good⟩ := (hB t).mp ht
      obtain ⟨rfl,rfl⟩ := rp_injective_l I Z.1 j ((real.2 a).mp aR) ((real.2 c).mp cR)
        ((real.2 a').mp a'R) ((real.2 c').mp c'R) act ac'
      obtain ⟨rfl,rfl⟩ := rp_injective_l I Z.1 j ((real.2 p).mp pR) ((real.2 q).mp qR)
        ((real.2 p').mp p'R) ((real.2 q').mp q'R) pq pq'
      have ex := fF.1.2 p x x' px px'
      have ey := fF.1.2 q y y' qy qy'
      subst x'; subst y'
      exact good
    · intro good
      exact (hB t).mpr ⟨tR,a,aR,c,cR,p,pR,q,qR,act,pq,x,xY,y,yY,px,qy,good⟩
  refine ⟨B,fF,fO,fun _ h => ((hB _).mp h).1,J,e,m,j,eR,mR,ne,?_,?_⟩
  · intro p q c t x y cR tR pq ect px qy
    exact (read eR cR tR pq ect px qy).trans
      ⟨fun h => h.elim And.right (fun h => (ne h.1).elim),fun h => .inl ⟨rfl,h⟩⟩
  · intro p q c t x y cR tR pq mct px qy
    exact (read mR cR tR pq mct px qy).trans
      ⟨fun h => h.elim (fun h => (ne h.1.symm).elim) And.right,fun h => .inr ⟨rfl,h⟩⟩

/-- In particular the actual below-Θ Jensen level has an internal
membership code, not merely an externally enumerable carrier. -/
theorem ja_below_theta_membership_code {ω R A S α Y θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ) (low : M.mem α θ)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (level : Ja_d (M := M) S α Y) :
    ∃ F B, RealMembershipPresentation I ω R Y F B := by
  obtain ⟨F,fF,fO⟩ := ja_below_theta_surjected_by_reals Z real theta low sub seed level
  obtain ⟨B,hB⟩ := real_membership_presentation_exists Z real fF fO
  exact ⟨F,B,hB⟩

end UltimateL.Intro.Remark44.Bounded

