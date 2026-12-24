import UBScaleFiniteLexMin
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include Z in
theorem finite_lex_order_l {w n Λ X : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (oΛ : M.IsOrdinal Λ)
    (words : M.IsFunctionSpace I X n Λ) :
    ∃ R, Rw_rel_d (LexPrefixLT n Λ) X R ∧ M.IsSetCodedWellOrder I R X := by
  let φ : BinarySchema 2 := ⟨closedₛ lexPrefixLT_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[Λ,n].get i,fun _=>n⟩
  have read x y : φ.denote ρ x y ↔ LexPrefixLT n Λ x y := by
    exact lexPrefixLT_sat_l Z.1 ((ρ.push x).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨R,rr⟩ := rw_rel_sep_l K (ZF.separates_l Z) φ ρ X
  have rel := rr.congr_l read
  have f x (hx : M.mem x X) : Fn0_d n Λ x := fn0_of_function_l K ((words x).mp hx)
  have on := (hw.isOrdinal K).mem nw
  have sub : M.MemberSubset n n := fun _ h=>h
  refine ⟨R,rel,rel.wellorder_l K (fun x hx=>lex_prefix_irrefl Z (f x hx))
    (fun x hx y hy z hz xy yz=>lex_prefix_trans Z on oΛ sub sub sub (f x hx) (f y hy) (f z hz) xy yz)
    (fun x hx y hy=> (lex_prefix_trichotomy Z on oΛ sub sub (f x hx) (f y hy)).imp_left
        (agreement_on_domain_eq Z (f x hx) (f y hy))) ?_⟩
  intro Y incl ne
  by_cases nonemptyΛ : ∃ a, M.mem a Λ
  · obtain ⟨x,hx,least⟩ := finite_lex_minimum Z hw nw oΛ nonemptyΛ
      (fun x hx=>f x (incl x hx)) ne
    exact ⟨x,hx,fun y hy=>(least y hy).imp_left (agreement_on_domain_eq Z
      (f x (incl x hx)) (f y (incl y hy)))⟩
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun y hy=>.inl (agreement_on_domain_eq Z (f x (incl x hx)) (f y (incl y hy))
      (fun i hi a aΛ edge=>(nonemptyΛ ⟨a,aΛ⟩).elim))⟩

set_option maxHeartbeats 1800000 in
include Z in
/-- The actual finite lex prefix space has an actual canonical ordinal
order type. Its collapse ranks are literal values, not an outside
ordering of a possibly nonstandard finite tuple. -/
theorem finite_lex_ordinal_rank {w n Λ : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (oΛ : M.IsOrdinal Λ) :
    ∃ X R η J, M.IsFunctionSpace I X n Λ ∧ M.IsSetCodedWellOrder I R X ∧
      M.IsOrdinal η ∧ M.IsSetBijectionFromTo I J X η ∧
      ∀ f g a b, Rd_entry_d f a J → Rd_entry_d g b J →
        (LexPrefixLE n Λ f g ↔ a=b ∨ M.mem a b) := by
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z I n Λ
  obtain ⟨R,read,wo⟩ := finite_lex_order_l Z hw nw oΛ space
  obtain ⟨η,ty,unique⟩ := ZF.wellOrderType_existsUnique Z I wo
  have oη := ty.isOrdinal Z I wo
  obtain ⟨J,collapse,range⟩ := ty
  have inj := collapse.isSetInjective Z I wo
  have fn : M.IsSetFunctionFromTo I J X η := ⟨collapse.1,collapse.2.1,fun x hx=>by
    obtain ⟨a,xa⟩ := (collapse.2.1 x).mp hx
    exact ⟨a,(range a).mpr ⟨x,xa⟩,xa⟩⟩
  have onto : M.IsSetSurjectiveOnto I J X η := fun a aη=>by
    obtain ⟨x,xa⟩ := (range a).mp aη
    exact ⟨x,(collapse.2.1 x).mpr ⟨a,xa⟩,xa⟩
  refine ⟨X,R,η,J,space,wo,oη,⟨⟨fn,inj⟩,onto⟩,?_⟩
  intro f g a b fa gb
  have fX := fn.input_mem_of_pairMember fa
  have gX := fn.input_mem_of_pairMember gb
  have ff := fn0_of_function_l K ((space f).mp fX)
  have gf := fn0_of_function_l K ((space g).mp gX)
  have lt : LexPrefixLT n Λ f g ↔ M.mem a b := by
    constructor
    · intro h
      exact (collapse.2.2.2 g gX b gb a).mpr ⟨f,fX,(read.entry_l K).mpr ⟨fX,gX,h⟩,fa⟩
    · intro ab
      obtain ⟨p,pX,pg,pa⟩ := (collapse.2.2.2 g gX b gb a).mp ab
      obtain rfl := inj p f a pa fa
      exact ((read.entry_l K).mp pg).2.2
  constructor
  · rintro (ag|less)
    · exact .inl (fn.1.2 f a b fa ((agreement_on_domain_eq Z ff gf ag).symm ▸ gb))
    · exact .inr (lt.mp less)
  · rintro (eq|ab)
    · have fg := inj f g a fa (eq.symm ▸ gb)
      subst g
      exact .inl (fun _ _ _ _ h=>h)
    · exact .inr (lt.mpr ab)
#print axioms finite_lex_order_l
#print axioms finite_lex_ordinal_rank
end UltimateL.HODSeat.UBScaleSource
