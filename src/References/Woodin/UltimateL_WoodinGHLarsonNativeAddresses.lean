import UltimateL_WoodinGHLarsonGeneratorOD
import UltimateL_WoodinGHLarsonGroupedAddressFormula

/-! The full local address formula takes no chosen enumeration and
no chosen degree representative: separate all real generators, use
the uniquely selected enumeration for each generator, and construct
the unique grouped address data. Its size follows from the internal
cardinality bound for the complete local set of reals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonImagePosition / ghLarsonImagePosition_m (Y A F e i) in M :=
  ⟪∃ y ∈ Y, rd_entry0_sat_l(y,i,A) ∧ rd_entry0_sat_l(y,e,F)⟫

private set_predicate GhLarsonImageFirst / ghLarsonImageFirst_m (Y A F e i) in M :=
  ⟪GhLarsonImagePosition(Y,A,F,e,i) ∧ ∀ j ∈ i, ¬ GhLarsonImagePosition(Y,A,F,e,j)⟫

/-- A surjective image of a set that injects into an ordinal also
injects into that ordinal, choosing the least indexed preimage. -/
theorem gh_larson_surjective_image_le_ordinal {Y Es F γ : M.Domain}
    (oγ : M.IsOrdinal γ) (f : M.IsSetFunctionFromTo J F Y Es) (onto : M.IsSetSurjectiveOnto J F Y Es)
    (sizeY : M.CardinalLessOrEqual J Y γ) : M.CardinalLessOrEqual J Es γ := by
  obtain ⟨A,Af,Ainj⟩ := sizeY
  have one e (eEs : M.mem e Es) : ∃ i, M.mem i γ ∧ GhLarsonImageFirst Y A F e i ∧
      ∀ j, M.mem j γ → GhLarsonImageFirst Y A F e j → j=i := by
    obtain ⟨y,yY,ye⟩ := onto e eEs
    obtain ⟨i,iγ,yi⟩ := Af.2.2 y yY
    obtainₛ D,read := ⟪j ∈ γ | GhLarsonImagePosition(Y,A,F,e,j)⟫
    obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨iγ,y,yY,yi,ye⟩⟩
    obtain ⟨jγ,jHit⟩ := (read j).mp jD
    have jFirst : GhLarsonImageFirst Y A F e j := ⟨jHit,fun k kj kh =>
      min k ((read k).mpr ⟨oγ.transitive j jγ k kj,kh⟩) kj⟩
    refine ⟨j,jγ,jFirst,fun k kγ kFirst => ?_⟩
    rcases oγ.compare_eq_l Z.1 kγ jγ with eq|kj|jk
    · exact eq
    · exact (jFirst.2 k kj kFirst.1).elim
    · exact (kFirst.2 j jk jHit).elim
  obtainₛ (point) H,Hf,Hread := ⟪e ∈ Es ↦ i ∈ γ | GhLarsonImageFirst(Y,A,F,e,i)⟫ using J
  case unique =>
    intro e eEs i j hi hj
    obtain ⟨v,_,_,uv⟩ := one e eEs
    obtain ⟨_,_,yi,_⟩ := hi.1
    obtain ⟨_,_,yj,_⟩ := hj.1
    exact (uv i (Af.output_mem_of_pairMember yi) hi).trans (uv j (Af.output_mem_of_pairMember yj) hj).symm
  case bound =>
    intro e i _ hi
    obtain ⟨_,_,yi,_⟩ := hi.1
    exact Af.output_mem_of_pairMember yi
  refine ⟨H,Hf,?_⟩
  intro e e' i he he'
  obtain ⟨y,_,yi,ye⟩ := ((Hread e i).mp he).2.1
  obtain ⟨y',_,yi',ye'⟩ := ((Hread e' i).mp he').2.1
  have eq := Ainj y y' i yi yi'
  exact f.1.2 y e e' ye (eq.symm ▸ ye')

private set_predicate GhLarsonEnumTotalize / ghLarsonEnumTotalize_m (A X d i a) in M using Z.1 :=
  ⟪rd_entry0_sat_l(a,i,A) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,d) ∧ ¬ ∃ x ∈ X, rd_entry0_sat_l(x,i,A))⟫

/-- An internal injection into δ gives a legal enumeration: invert it
on its image and fill gaps at an arbitrary fixed point. The arbitrary
point is only used to prove existence, not by the canonical selector. -/
theorem gh_larson_legal_enumeration_of_size {δ X : M.Domain}
    (oδ : M.IsOrdinal δ) (sizeX : M.CardinalLessOrEqual J X δ) :
    ∃ e, GhLarsonLegalEnumeration_d Z δ X e := by
  classical
  by_cases ne : ∃ d, M.mem d X
  · obtain ⟨d,dX⟩ := ne
    obtain ⟨A,Af,Ainj⟩ := sizeX
    have eb a i (h : GhLarsonEnumTotalize A X d i a) : M.mem a X :=
      h.elim (fun h => Af.input_mem_of_pairMember h) (fun h => h.1.symm ▸ dX)
    have total i : ∃ a, GhLarsonEnumTotalize A X d i a := by
      by_cases yes : ∃ a, M.mem a X ∧ Rd_entry_d a i A
      · obtain ⟨a,_,hit⟩ := yes
        exact ⟨a,.inl hit⟩
      · exact ⟨d,.inr ⟨rfl,yes⟩⟩
    obtainₛ (point) E,Ef,read := ⟪i ∈ δ ↦ a ∈ X | GhLarsonEnumTotalize(A,X,d,i,a)⟫ using J
    case unique =>
      intro i _ a a' h h'
      rcases h with ae|⟨rfl,no⟩ <;> rcases h' with ae'|⟨eq,no'⟩
      · exact Ainj a a' i ae ae'
      · exact (no' ⟨a,Af.input_mem_of_pairMember ae,ae⟩).elim
      · exact (no ⟨a',Af.input_mem_of_pairMember ae',ae'⟩).elim
      · exact eq.symm
    exact ⟨E,δ,oδ,(fun _ h => h),Ef,fun a aX => by
      obtain ⟨i,iδ,ai⟩ := Af.2.2 a aX
      exact ⟨i,iδ,(read i a).mpr ⟨iδ,.inl ai⟩⟩⟩
  · obtainₛ a,zero := ⟪∅[M]⟫
    have emptyX x (hx : M.mem x X) : False := ne ⟨x,hx⟩
    have noEdge i j : ¬ Rd_entry_d i j a := fun ⟨p,_,hp⟩ => zero p hp
    have fn : M.IsSetFunctionFromTo J a a X :=
      ⟨⟨fun p hp => (zero p hp).elim,fun i j _ h _ => (noEdge i j h).elim⟩,
        fun i => iff_of_false (zero i) (fun ⟨j,h⟩ => noEdge i j h),fun i hi => (zero i hi).elim⟩
    exact ⟨a,a,Structure.IsOrdinal.of_no_members zero,(fun i hi => (zero i hi).elim),fn,
      fun x xx => (emptyX x xx).elim⟩

set_predicate GhLarsonNativeAddressValue / ghLarsonNativeAddressValue_m (S R δ X Q t) in M using Z :=
  ⟪∃ Y Es, GhLarsonGeneratorSet(S,R,Y) ∧ GhLarsonSelectedEnumerationSet(S,Y,δ,X,Es) ∧
    GhLarsonAddressValue(δ,X,Es,Q,t)⟫

theorem gh_larson_native_address_bijection {S R δ X Q t : M.Domain}
    (code : GhLarsonNativeAddressValue Z S R δ X Q t) :
    ∃ θ inv, M.IsOrdinal θ ∧ M.MemberSubset θ δ ∧ M.IsSetBijectionFromTo J inv θ X := by
  obtain ⟨Y,Es,_,_,F,P,θ,inv,_,_,d,_,_,_⟩ := code
  have data := (gh_larson_address_data_iff Z).mp d
  exact ⟨θ,inv,data.ordinal,data.bound,data.inverse⟩

/-- Native execution needs just one existing enumeration of `X`, a
bound on the local reals, and a proof that the model is generated by S
and some real. The generator witnessing nonemptiness does not occur
in the relation selecting the output. -/
theorem gh_larson_native_address_value_exists_unique {w κ S R δ X Q γ : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (card : M.IsCardinal J δ) (wδ : M.mem w δ) (γδ : M.mem γ δ)
    (real : ∀ y, M.mem y R → Fn0_d w w y) (sizeR : M.CardinalLessOrEqual J R γ)
    (generator : ∃ y, M.mem y R ∧ GhLarsonNativeGenerator (M:=M) S y)
    (enum : ∃ e, GhLarsonLegalEnumeration_d Z δ X e) (syntaxWO : M.IsSetCodedWellOrder J Q X) :
    ∃ t, GhLarsonNativeAddressValue Z S R δ X Q t ∧
      ∀ t', GhLarsonNativeAddressValue Z S R δ X Q t' → t'=t := by
  obtain ⟨Y,readY⟩ := gh_larson_generator_set_exists Z S R
  obtain ⟨y,yr,gen⟩ := generator
  obtain ⟨Es,F,readEs,family,f,onto,_⟩ := gh_larson_native_selected_family_exists Z ow oκ Sκ real readY
    ⟨y,(readY y).mpr ⟨yr,gen⟩⟩ enum
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J (fun a ha => ((readY a).mp ha).1)
  obtain ⟨_,inj⟩ := sizeR
  have sizeY := ZF.exists_compositionInjection Z J incl inj
  have sizeEs := gh_larson_surjective_image_le_ordinal Z (card.1.mem γδ) f onto sizeY
  obtain ⟨t,ok,unique⟩ := gh_larson_address_value_exists_unique Z ow card wδ syntaxWO family ⟨γ,γδ,sizeEs⟩
  refine ⟨t,⟨Y,Es,readY,readEs,ok⟩,?_⟩
  rintro t' ⟨Y',Es',readY',readEs',ok'⟩
  have e : Y'=Y := gh_larson_generator_set_unique Z readY' readY
  subst Y'
  have e : Es'=Es := Z.1.eq_of_same_members Es' Es (fun a => (readEs' a).trans (readEs a).symm)
  subst Es'
  exact unique t' ok'

theorem gh_larson_native_addresses_of_size {w κ S R δ X Q γ : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (card : M.IsCardinal J δ) (wδ : M.mem w δ) (γδ : M.mem γ δ)
    (real : ∀ y, M.mem y R → Fn0_d w w y) (sizeR : M.CardinalLessOrEqual J R γ)
    (generator : ∃ y, M.mem y R ∧ GhLarsonNativeGenerator (M:=M) S y)
    (sizeX : M.CardinalLessOrEqual J X δ) (syntaxWO : M.IsSetCodedWellOrder J Q X) :
    ∃ t, GhLarsonNativeAddressValue Z S R δ X Q t ∧
      ∀ t', GhLarsonNativeAddressValue Z S R δ X Q t' → t'=t :=
  gh_larson_native_address_value_exists_unique Z ow oκ Sκ card wδ γδ real sizeR generator
    (gh_larson_legal_enumeration_of_size Z card.1 sizeX) syntaxWO

#print axioms gh_larson_surjective_image_le_ordinal
#print axioms gh_larson_legal_enumeration_of_size
#print axioms gh_larson_native_address_bijection
#print axioms gh_larson_native_address_value_exists_unique
#print axioms gh_larson_native_addresses_of_size
end UltimateL.Intro.RankMarker
