import UltimateL_WoodinSTBlendCatalogue

/-! The literal disjoint sum for the part of Larson 9.8 used by
the tree theorem. Strengthening never changes summands. Dense rows
contain the whole of every other summand. Redundant labels (and
unused ordinal slots) are filled with the entire condition space. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ X G Y F Q W J₀ t a b d e j U : M.Domain}

set_predicate GhSTSumCondition / ghSTSumCondition_m (C d) in M :=
  ⟪∃ A f P L B τ E₀, GhSTComponent(C,A,f,P,L,B,τ,E₀) ∧ ∃ a ∈ P, rd_entry0_sat_l(a,d,f)⟫

set_predicate GhSTSumOrder / ghSTSumOrder_m (C d e) in M :=
  ⟪∃ A f P L B τ E₀, GhSTComponent(C,A,f,P,L,B,τ,E₀) ∧
    ∃ a ∈ P, ∃ b ∈ P, rd_entry0_sat_l(a,d,f) ∧ rd_entry0_sat_l(b,e,f) ∧ rd_entry0_sat_l(a,b,L)⟫

set_predicate GhSTSumTest / ghSTSumTest_m (C j d) in M :=
  ⟪∀ A f P L B τ E₀, GhSTComponent(C,A,f,P,L,B,τ,E₀) →
    ∀ a b V, rd_entry0_sat_l(a,j,f) → rd_entry0_sat_l(b,d,f) → rd_entry0_sat_l(a,V,B) → b ∈ V⟫

set_predicate GhSTSumDigit / ghSTSumDigit_m (C d i x) in M :=
  ⟪∃ A f P L B τ E₀, GhSTComponent(C,A,f,P,L,B,τ,E₀) ∧
    ∃ a ∈ P, rd_entry0_sat_l(a,d,f) ∧ GhLarsonNamePair(τ,a,i,x)⟫

structure GhSTSum (w D C Q W J₀ t : M.Domain) : Prop where
  condition : ∀ d, M.mem d Q ↔ GhSTSumCondition (M:=M) C d
  order : ∀ d e, Rd_entry_d d e W ↔ GhSTSumOrder (M:=M) C d e
  rows : M.IsSetFunction J J₀
  total : ∀ j, M.mem j D ↔ ∃ U, Rd_entry_d j U J₀
  test : ∀ {j U}, Rd_entry_d j U J₀ → ∀ d, M.mem d U ↔ M.mem d Q ∧ GhSTSumTest (M:=M) C j d
  digit : ∀ d i x, GhLarsonNamePair t d i x ↔ M.mem i w ∧ M.mem x w ∧ GhSTSumDigit (M:=M) C d i x

set_option maxHeartbeats 2100000 in
theorem gh_st_tagged_sum (cat : GhSTCatalogue Z w R θ D C E) :
    ∃ Q W J₀ t, GhSTSum Z w D C Q W J₀ t := by
  obtainₛ Q,cond := ⟪d ∈ D | GhSTSumCondition(C,d)⟫
  have cq d : M.mem d Q ↔ GhSTSumCondition (M:=M) C d := by
    refine ⟨fun dq => ((cond d).mp dq).2,fun hit => (cond d).mpr ⟨?_,hit⟩⟩
    obtain ⟨_,_,_,_,_,_,_,part,_,_,ad⟩ := hit
    exact (cat.emb part).1.output_mem_of_pairMember ad
  obtainₛ W,_rel,order := ⟪d,e ∈ Q | GhSTSumOrder(C,d,e)⟫ using J
  obtainₛ Power,pow := ⟪𝒫(Q)⟫
  obtainₛ (point) J₀,jf,rows :=
    ⟪j ∈ D ↦ U ∈ Power | ∀ d, d ∈ U ↔ d ∈ Q ∧ GhSTSumTest(C,j,d)⟫ using J
  case value =>
    intro j _
    obtainₛ U,cut := ⟪d ∈ Q | GhSTSumTest(C,j,d)⟫
    exact ⟨U,(pow U).mpr (fun d du => ((cut d).mp du).1),cut,
      fun V eq => Z.1.eq_of_same_members U V (fun d => (cut d).trans (eq d).symm)⟩
  obtainₛ Pairs,pa := ⟪w × w⟫ using J
  obtainₛ U,un := ⟪Q ∪ Pairs⟫
  obtainₛ t,_r,name := ⟪d,p ∈ U | ∃ i ∈ w, ∃ x ∈ w,
    kpair0_sat_l(p,i,x) ∧ GhSTSumDigit(C,d,i,x)⟫ using J
  refine ⟨Q,W,J₀,t,cq,?_,jf.1,jf.2.1,fun {_ _} jv => ((rows _ _).mp jv).2,?_⟩
  · intro d e
    refine ⟨fun de => ((order d e).mp de).2.2,fun hit => (order d e).mpr ?_⟩
    obtain ⟨A,f,P,L,B,τ,E₀,part,a,ap,b,bp,ad,be,ab⟩ := hit
    exact ⟨(cq d).mpr ⟨A,f,P,L,B,τ,E₀,part,a,ap,ad⟩,
      (cq e).mpr ⟨A,f,P,L,B,τ,E₀,part,b,bp,be⟩,A,f,P,L,B,τ,E₀,part,a,ap,b,bp,ad,be,ab⟩
  · intro d i x
    constructor
    · rintro ⟨p,tag,dp⟩
      obtain ⟨_,_,i',iw,x',xw,tag',hit⟩ := (name d p).mp dp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨iw,xw,hit⟩
    · rintro ⟨iw,xw,hit⟩
      obtain ⟨p,tag⟩ := J.total i x
      refine ⟨p,tag,(name d p).mpr ⟨(un d).mpr (.inl ?_),
        (un p).mpr (.inr ((pa p).mpr ⟨i,iw,x,xw,tag⟩)),i,iw,x,xw,tag,hit⟩⟩
      obtain ⟨A,f,P,L,B,τ,E₀,part,a,ap,ad,_⟩ := hit
      exact (cq d).mpr ⟨A,f,P,L,B,τ,E₀,part,a,ap,ad⟩

theorem gh_st_tagged_legal (cat : GhSTCatalogue Z w R θ D C E)
    (sum : GhSTSum Z w D C Q W J₀ t) (d : M.Domain) :
    M.mem d D ↔ GhLarsonLegalLabel Q J₀ d := by
  refine ⟨fun dd => .inr ((sum.total d).mp dd),?_⟩
  rintro (dq|dense)
  · obtain ⟨_,_,_,_,_,_,_,part,_,_,ad⟩ := (sum.condition d).mp dq
    exact (cat.emb part).1.output_mem_of_pairMember ad
  exact (sum.total d).mpr dense

#print axioms gh_st_tagged_sum
#print axioms gh_st_tagged_legal
end UltimateL.Intro.RankMarker
