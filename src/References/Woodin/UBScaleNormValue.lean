import UBScaleStandardLimit
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate PrefixRankFrame / prefixRankFrame_m (n Λ X R J) in M using Z, Z.1, I :=
  ⟪Formula.satisfies_isFunctionSpace_iff(X,n,Λ) ∧
    (∀ p, p ∈ R ↔ ∃ f ∈ X, ∃ g ∈ X, kpair0_sat_l(p,f,g) ∧ LexPrefixLT(n,Λ,f,g)) ∧
    Formula.satisfies_isSetCodedWellOrder_iff(R,X) ∧
    Formula.satisfies_isWellOrderCollapseFunction_iff(J,R,X,X)⟫
set_predicate NormValue / normValue_m (w Λ Y F T n x a) in M using Z, Z.1, I :=
  ⟪∃ X R J b f p, PrefixRankFrame(n,Λ,X,R,J) ∧ GhChartLeftmost(w,Y,F,T,x,b) ∧
    Formula.satisfies_isRightFunctionProjection_iff(f,b,w,Λ) ∧
    Formula.satisfies_isRestriction_iff(p,f,n) ∧ rd_entry0_sat_l(p,a,J)⟫

include Z in
theorem prefix_frame_exists {w n Λ : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (oΛ : M.IsOrdinal Λ) :
    ∃ X R J, PrefixRankFrame Z n Λ X R J := by
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z I n Λ
  obtain ⟨R,rel,order⟩ := finite_lex_order_l Z hw nw oΛ space
  obtain ⟨η,⟨J,hJ,range⟩,_⟩ := ZF.wellOrderType_existsUnique Z I order
  exact ⟨X,R,J,space,rel,order,hJ⟩

include Z in
theorem prefix_frame_unique {n Λ X R J X' R' J' : M.Domain}
    (p : PrefixRankFrame Z n Λ X R J) (q : PrefixRankFrame Z n Λ X' R' J') :
    X=X' ∧ R=R' ∧ J=J' := by
  obtain rfl : X'=X := Z.1.eq_of_same_members _ _ (fun u=>(q.1 u).trans (p.1 u).symm)
  obtain rfl : R'=R := Rw_rel_d.unique_l Z.1 q.2.1 p.2.1
  have eq := q.2.2.2.eq_of_collapseValue_unique Z I p.2.2.1 p.2.2.2 (by
    intro current hCurrent first second hFirst hSecond
    obtain ⟨selected,hSelected,hUnique⟩ := ZF.wellOrderCollapseValue_existsUnique Z I p.2.2.1 current hCurrent
    exact (hUnique first hFirst).trans (hUnique second hSecond).symm)
  exact ⟨rfl,rfl,eq.symm⟩

include Z in
theorem prefix_rank_read {n Λ X R J f g a b : M.Domain}
    (p : PrefixRankFrame Z n Λ X R J)
    (fa : Rd_entry_d f a J) (gb : Rd_entry_d g b J) :
    LexPrefixLE n Λ f g ↔ a=b ∨ M.mem a b := by
  let collapse := p.2.2.2
  have inj := collapse.isSetInjective Z I p.2.2.1
  have fX := (collapse.2.1 f).mpr ⟨a,fa⟩
  have gX := (collapse.2.1 g).mpr ⟨b,gb⟩
  have ff := fn0_of_function_l K ((p.1 f).mp fX)
  have gf := fn0_of_function_l K ((p.1 g).mp gX)
  have lt : LexPrefixLT n Λ f g ↔ M.mem a b := by
    constructor
    · intro h
      exact (collapse.2.2.2 g gX b gb a).mpr ⟨f,fX,(Rw_rel_d.entry_l K p.2.1).mpr ⟨fX,gX,h⟩,fa⟩
    · intro ab
      obtain ⟨t,tX,tg,ta⟩ := (collapse.2.2.2 g gX b gb a).mp ab
      obtain rfl := inj t f a ta fa
      exact ((Rw_rel_d.entry_l K p.2.1).mp tg).2.2
  constructor
  · rintro (ag|less)
    · exact .inl (collapse.1.2 f a b fa ((agreement_on_domain_eq Z ff gf ag).symm ▸ gb))
    · exact .inr (lt.mp less)
  · rintro (eq|ab)
    · have fg := inj f g a fa (eq.symm ▸ gb)
      subst g
      exact .inl (fun _ _ _ _ h=>h)
    · exact .inr (lt.mpr ab)

include Z in
theorem prefix_rank_ordinal {n Λ X R J f a : M.Domain}
    (p : PrefixRankFrame Z n Λ X R J) (fa : Rd_entry_d f a J) : M.IsOrdinal a := by
  obtain ⟨η,range⟩ := ZF.exists_range_of_setFunction Z I p.2.2.2.1 p.2.2.2.2.1
  have ty : M.IsWellOrderType I R X η := ⟨J,p.2.2.2,range⟩
  exact (ty.isOrdinal Z I p.2.2.1).mem ((range a).mpr ⟨f,fa⟩)

include Z in
theorem norm_value_exists {w Λ Y F T n x : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ) (nw : M.mem n w)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (hit : Tp_projection_d I w w Y F T x) : ∃ a, NormValue Z w Λ Y F T n x a := by
  obtain ⟨X,R,J,fr⟩ := prefix_frame_exists Z hw nw oΛ
  obtain ⟨b,least⟩ := gh_chart_leftmost_exists Z hw oΛ pair fs hit
  obtain ⟨f,rf⟩ := tp_right_l I Z pair least.1.1
  obtain ⟨p,pf,cut,_⟩ := ds_prefix_l I Z hw rf.1 nw
  obtain ⟨a,pa⟩ := (fr.2.2.2.2.1 p).mp ((fr.1 p).mpr pf)
  exact ⟨a,X,R,J,b,f,p,fr,least,rf,cut,pa⟩

include Z in
theorem norm_value_unique {w Λ Y F T n x a a' : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ)
    (p : NormValue Z w Λ Y F T n x a) (q : NormValue Z w Λ Y F T n x a') : a=a' := by
  obtain ⟨X,R,J,b,f,p,fr,lb,rf,cut,pa⟩ := p
  obtain ⟨X',R',J',b',f',p',fr',lb',rf',cut',pa'⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := prefix_frame_unique Z fr fr'
  obtain rfl := gh_chart_leftmost_unique Z hw oΛ pair lb lb'
  obtain rfl := right_projection_unique Z rf rf'
  obtain rfl := cut.eq Z.1 cut'
  exact fr.2.2.2.1.2 _ _ _ pa pa'

include Z in
theorem norm_value_ordinal {w Λ Y F T n x a : M.Domain}
    (p : NormValue Z w Λ Y F T n x a) : M.IsOrdinal a := by
  obtain ⟨X,R,J,b,f,p,fr,lb,rf,cut,pa⟩ := p
  exact prefix_rank_ordinal Z fr pa

include Z in
theorem norm_value_prefix {w Λ Y F T n x a : M.Domain}
    (p : NormValue Z w Λ Y F T n x a) :
    ∃ f, LeastRight Z w Λ Y F T x f ∧
      ∃ X R J q, PrefixRankFrame Z n Λ X R J ∧ M.IsRestrictionOf I q f n ∧ Rd_entry_d q a J := by
  obtain ⟨X,R,J,b,f,p,fr,lb,rf,cut,pa⟩ := p
  exact ⟨f,⟨b,lb,rf⟩,X,R,J,p,fr,cut,pa⟩
#print axioms prefix_frame_unique
#print axioms norm_value_exists
#print axioms norm_value_unique
#print axioms norm_value_ordinal
end UltimateL.HODSeat.UBScaleSource
