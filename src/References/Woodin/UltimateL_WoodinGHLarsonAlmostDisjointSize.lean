import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingPoset
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! Internal size of the almost-disjoint coding poset. All finite
subsets are actual ranges of internally finite words. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonADRange / ghLarsonADRange_m (f A) in M :=
  ⟪∀ a, a ∈ A ↔ ∃ i, rd_entry0_sat_l(i,a,f)⟫

include Z in
theorem gh_larson_ad_finite_enumeration {w X A : M.Domain}
    (hw : M.IsOmega w) (fin : Finite_d J w A) (sub : M.MemberSubset A X) :
    ∃ n f, M.mem n w ∧ M.IsSetFunctionFromTo J f n X ∧ GhLarsonADRange (M:=M) f A := by
  by_cases nonempty : ∃ a, M.mem a A
  · obtain ⟨n,nw,g,inj⟩ := fin
    obtain ⟨a,aA⟩ := nonempty
    obtainₛ (point) f,ff,read := ⟪i ∈ n ↦ b ∈ A |
      rd_entry0_sat_l(b,i,g) ∨
        ((∀ c ∈ A, ¬ rd_entry0_sat_l(c,i,g)) ∧ b = a)⟫ using J
    case value =>
      intro i _
      by_cases has : ∃ b, M.mem b A ∧ Rd_entry_d b i g
      · obtain ⟨b,bA,bi⟩ := has
        refine ⟨b,bA,.inl bi,?_⟩
        rintro c (ci|⟨no,_⟩)
        · exact inj.2 b c i bi ci
        · exact (no b bA bi).elim
      · refine ⟨a,aA,.inr ⟨fun c cA ci => has ⟨c,cA,ci⟩,rfl⟩,?_⟩
        rintro c (ci|⟨_,e⟩)
        · exact (has ⟨c,inj.1.input_mem_of_pairMember ci,ci⟩).elim
        · exact e.symm
    have fX : M.IsSetFunctionFromTo J f n X := ⟨ff.1,ff.2.1,fun i ii => by
      obtain ⟨b,bA,ib⟩ := ff.2.2 i ii
      exact ⟨b,sub b bA,ib⟩⟩
    exact ⟨n,f,nw,fX,fun b => ⟨fun bA => by
      obtain ⟨i,ii,bi⟩ := inj.1.2.2 b bA
      exact ⟨i,(read i b).mpr ⟨ii,.inl bi⟩⟩,
      fun ⟨i,ib⟩ => ff.output_mem_of_pairMember ib⟩⟩
  · obtain ⟨n,empty,nw⟩ := hw.1.1
    have fn : Fn0_d n X n := ⟨fun p hp => (empty p hp).elim,fun i ii => (empty i ii).elim,
      fun i ii => (empty i ii).elim⟩
    refine ⟨n,n,nw,fn0_function_l K fn,fun a => ⟨fun aA => (nonempty ⟨a,aA⟩).elim,?_⟩⟩
    rintro ⟨i,p,_,pn⟩
    exact (empty p pn).elim

include Z in
theorem gh_larson_ad_finite_subsets_bound (C : M.Models ZFC) {w κ : M.Domain}
    (hw : M.IsOmega w) (hk : M.IsInfiniteCardinal J w κ) :
    ∃ A, (∀ a, M.mem a A ↔ M.MemberSubset a κ ∧ Finite_d J w a) ∧
      M.CardinalLessOrEqual J A κ := by
  obtainₛ V,pow := ⟪𝒫(κ)⟫
  obtainₛ A,read := ⟪a ∈ V | Finite_d(w,a)⟫ using J
  have aa a := (read a).trans (and_congr_left' (pow a))
  obtain ⟨S,ss⟩ := ZF.fseq_space_exists_l J Z hw κ
  have kk : M.CardinalLessOrEqual J κ κ :=
    ZF.exists_inclusionInjection Z J (show M.MemberSubset κ κ from fun _ h => h)
  obtain ⟨g,gg⟩ := ZF.fseq_bound_l J Z hw hk kk ss
  obtainₛ (point) r,ff,rr := ⟪f ∈ S ↦ a ∈ A | GhLarsonADRange(f,a)⟫ using J
  case value =>
    intro f fS
    obtain ⟨n,nw,fn⟩ := (ss f).mp fS
    obtainₛ U,uu := ⟪a ∈ κ | ∃ i ∈ n, rd_entry0_sat_l(i,a,f)⟫
    have df : M.IsSetFunctionFromTo J f n U := ⟨fn.1,fn.2.1,fun i ii => by
      obtain ⟨a,ak,ia⟩ := fn.2.2 i ii
      exact ⟨a,(uu a).mpr ⟨ak,i,ii,ia⟩,ia⟩⟩
    have nf : Finite_d J w n := ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
    have uf := ZF.finite_image_l J Z hw nf df (fun a aU => ((uu a).mp aU).2)
    have Uread : GhLarsonADRange (M:=M) f U := fun a =>
      (uu a).trans ⟨fun ⟨_,i,_,ia⟩ => ⟨i,ia⟩,fun ⟨i,ia⟩ =>
        ⟨fn.output_mem_of_pairMember ia,i,fn.input_mem_of_pairMember ia,ia⟩⟩
    exact ⟨U,(aa U).mpr ⟨fun a aU => ((uu a).mp aU).1,uf⟩,Uread,
      fun a ra => Z.1.eq_of_same_members U a fun b => (Uread b).trans (ra b).symm⟩
  have onto : M.IsSetSurjectiveOnto J r S A := by
    intro a aA
    obtain ⟨sub,fin⟩ := (aa a).mp aA
    obtain ⟨n,f,nw,fn,ra⟩ := gh_larson_ad_finite_enumeration Z hw fin sub
    have fS := (ss f).mpr ⟨n,nw,fn⟩
    exact ⟨f,fS,(rr f a).mpr ⟨fS,ra⟩⟩
  obtain ⟨h,hh⟩ := ZFC.surjection_bound_l J C ff onto
  exact ⟨A,aa,ZF.exists_compositionInjection Z J hh gg⟩

include Z in
theorem gh_larson_ad_poset_size (C : M.Models ZFC) {w κ B Y T P R : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    (wk : M.MemberSubset w κ) (hk : M.IsInfiniteCardinal J w κ) :
    M.CardinalLessOrEqual J P κ := by
  obtain ⟨A,aa,ac⟩ := gh_larson_ad_finite_subsets_bound Z C hw hk
  obtainₛ U,uu := ⟪A × A⟫ using J
  obtain ⟨g,gg⟩ := ZF.infinite_product_l J Z hw hk ac ac uu
  have sub : M.MemberSubset P U := by
    intro p pp
    obtain ⟨s,F,tag,c⟩ := (O.point p).mp pp
    exact (uu p).mpr ⟨s,(aa s).mpr ⟨fun i is' => wk i (c.1 i is'),c.2.1⟩,
      F,(aa F).mpr ⟨fun i iF => (c.2.2.1 i iF).1,c.2.2.2⟩,tag⟩
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z J sub
  exact ZF.exists_compositionInjection Z J ff gg

#print axioms gh_larson_ad_finite_enumeration
#print axioms gh_larson_ad_finite_subsets_bound
#print axioms gh_larson_ad_poset_size
end UltimateL.Intro.RankMarker
