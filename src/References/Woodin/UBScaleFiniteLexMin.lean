import UBScaleLexLeast
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem lex_prefix_le_transfer {n Λ f g x y : M.Domain}
    (on : M.IsOrdinal n) (xf : PrefixAgreement n Λ x f) (fx : PrefixAgreement n Λ f x)
    (gy : PrefixAgreement n Λ g y) (le : LexPrefixLE n Λ f g) : LexPrefixLE n Λ x y := by
  rcases le with ag | ⟨i,in',ag,a,aΛ,b,bΛ,ia,ib,ab⟩
  · exact .inl (agreement_trans xf (agreement_trans ag gy))
  · have sub := on.transitive.memberSubset in'
    exact .inr ⟨i,in',agreement_trans (agreement_mono sub xf) (agreement_trans ag (agreement_mono sub gy)),
      a,aΛ,b,bΛ,fx i in' a aΛ ia,gy i in' b bΛ ib,ab⟩
include Z in
theorem pad_finite_word {w n Λ x a : M.Domain}
    (sub : M.MemberSubset n w) (xa : Fn0_d n Λ x) (aΛ : M.mem a Λ) :
    ∃ h, Fn0_d w Λ h ∧ (∀ i, M.mem i n → ∀ v, Rd_entry_d i v h ↔ Rd_entry_d i v x) := by
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ v ∈ Λ | rd_entry0_sat_l(i,v,x) ∨ (¬ i ∈ n ∧ v=a)⟫ using I
  case value =>
    intro i iw
    by_cases in' : M.mem i n
    · obtain ⟨v,vΛ,iv⟩ := xa.2.1 i in'
      exact ⟨v,vΛ,.inl iv,fun t ht=>ht.elim (fun it=>((fn0_function_l K xa).1.2 i t v it iv).symm)
         (fun bad=>(bad.1 in').elim)⟩
    · exact ⟨a,aΛ,.inr ⟨in',rfl⟩,fun t ht=>ht.elim
        (fun it=>(in' (xa.bound_l it).1).elim) (fun bad=>bad.2.symm)⟩
  exact ⟨h,fn0_of_function_l K hf,fun i in' v=>
    ⟨fun hv=>((read i v).mp hv).2.elim id (fun bad=>(bad.1 in').elim),
      fun iv=>(read i v).mpr ⟨sub i in',.inl iv⟩⟩⟩
set_predicate FiniteWordMatches / finiteWordMatches_m (n x p) in M :=
  ⟪∀ i ∈ n, ∀ u a b, rd_entry0_sat_l(i,u,p) → kpair0_sat_l(u,a,b) → rd_entry0_sat_l(i,b,x)⟫
set_option maxHeartbeats 2200000 in
include Z in
theorem finite_lex_minimum {w n Λ X : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (oΛ : M.IsOrdinal Λ)
    (nonemptyΛ : ∃ a, M.mem a Λ)
    (words : ∀ x, M.mem x X → Fn0_d n Λ x) (nonempty : ∃ x, M.mem x X) :
    ∃ x, M.mem x X ∧ ∀ y, M.mem y X → LexPrefixLE n Λ x y := by
  have on := (hw.isOrdinal K).mem nw
  have sub := (hw.isOrdinal K).transitive.memberSubset nw
  obtain ⟨a,aΛ⟩ := nonemptyΛ
  obtain ⟨z,ze,zw⟩ := hw.1.1
  obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z I w Λ
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtainₛ T,tr := ⟪p ∈ F | ∃ x ∈ X, FiniteWordMatches(n,x,p)⟫
  have tree : Tree_d F T := by
    refine ⟨fun p pt=>((tr p).mp pt).1,?_⟩
    intro p pt q qF qp
    obtain ⟨_,x,xX,hit⟩ := (tr p).mp pt
    exact (tr q).mpr ⟨qF,x,xX,fun i in' u a b iu ab=>
      hit i in' u a b (iu.elim fun d h=>⟨d,h.1,qp d h.2⟩) ab⟩
  have branchFor x (xX : M.mem x X) :
      ∃ h b, Fn0_d w Λ h ∧ (∀ i, M.mem i n → ∀ v, Rd_entry_d i v h ↔ Rd_entry_d i v x) ∧
        GhChartBranch Z w Y F T c b ∧ M.IsRightFunctionProjection I h b w Λ := by
    obtain ⟨h,hf,read⟩ := pad_finite_word Z sub (words x xX) aΛ
    obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z prod cf hf
    obtain ⟨left,right⟩ := zip_projections Z cf hf zip
    have bt : Branch_d F T b := by
      intro p pF pb
      refine (tr p).mpr ⟨pF,x,xX,?_⟩
      intro i in' u a' b' iu ab
      exact (read i in' b').mp ((right.2 i b').mpr
        ⟨u,a',iu.elim fun d hh=>⟨d,hh.1,pb d hh.2⟩,ab⟩)
    exact ⟨h,b,hf,read,⟨fn0_function_l K bf,bt,left⟩,right⟩
  obtain ⟨u,uX⟩ := nonempty
  obtain ⟨h,b,hf,read,br,right⟩ := branchFor u uX
  obtain ⟨p,least⟩ := gh_chart_leftmost_exists Z hw oΛ prod fs ⟨b,br⟩
  obtain ⟨f,rf⟩ := tp_right_l I Z prod least.1.1
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw least.1.1 nw
  have st := least.1.2.1 s ((fs s).mpr ⟨n,nw,sf⟩) ((ds_restrict_iff_l I sf least.1.1.1).mp cut)
  obtain ⟨_,x,xX,hit⟩ := (tr s).mp st
  have fx : PrefixAgreement n Λ f x := by
    intro i in' a aΛ ia
    obtain ⟨v,c,iv,pr⟩ := (rf.2 i a).mp ia
    exact hit i in' v c a ((cut.2 i v).mpr ⟨in',iv⟩) pr
  have xf := agreement_symm Z sub (fn0_of_function_l K rf.1) (words x xX) fx
  refine ⟨x,xX,fun y yX=>?_⟩
  obtain ⟨g,p',gf,gRead,pb,rg⟩ := branchFor y yX
  have gy : PrefixAgreement n Λ g y := fun i hi a _ ia=>(gRead i hi a).mp ia
  exact lex_prefix_le_transfer on xf fx gy (leftmost_prefix_le Z hw oΛ nw prod least pb rf rg)
#print axioms finite_lex_minimum
end UltimateL.HODSeat.UBScaleSource
