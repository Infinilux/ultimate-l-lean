import UltimateL_WoodinGHLarsonRawFields
import UltimateL_WoodinGHLarsonCollectAtlas
import UltimateL_WoodinGHLarsonConditionSyntaxOrder
import UltimateL_WoodinGHLarsonNativeAddresses
import UltimateL_WoodinGHLarsonLocalCardinalBounds

/-! The literal, single-valued local coordinate formula, before
relativizing it to L[S,x]. It builds the whole numbered payload from
the same fixed genuine Boolean graph, the true local reals, and the
two cardinal-arithmetic bounds. A generator and local enumeration
are used only in the existence proof, not in the formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonAddressTail / ghLarsonAddressTail_m (t α ep) in M :=
  ⟪∃ F Q a b, kpair0_sat_l(t,F,a) ∧ kpair0_sat_l(a,Q,b) ∧ kpair0_sat_l(b,α,ep)⟫

include Z in
theorem gh_larson_address_tail_unique {t α ep β er : M.Domain}
    (h : GhLarsonAddressTail (M:=M) t α ep) (k : GhLarsonAddressTail (M:=M) t β er) :
    α=β ∧ ep=er := by
  obtain ⟨F,Q,a,b,ta,ab,be⟩ := h
  obtain ⟨F',Q',a',b',ta',ab',be'⟩ := k
  obtain ⟨rfl,rfl⟩ := J.injective ta ta'
  obtain ⟨rfl,rfl⟩ := J.injective ab ab'
  exact J.injective be be'

theorem gh_larson_address_tail_exists {S R δ X Q t : M.Domain}
    (a : GhLarsonNativeAddressValue Z S R δ X Q t) :
    ∃ α ep, GhLarsonAddressTail (M:=M) t α ep ∧ M.IsOrdinal α ∧ M.MemberSubset α δ ∧
      M.IsSetBijectionFromTo J ep α X := by
  obtain ⟨Y,Es,_,_,F,Q',α,ep,u,v,data,c₀,c₁,c₂⟩ := a
  have d := (gh_larson_address_data_iff Z).mp data
  exact ⟨α,ep,⟨F,Q',u,v,c₀,c₁,c₂⟩,d.ordinal,d.bound,d.inverse⟩

set_option maxHeartbeats 3000000 in
set_predicate GhLarsonNumberedFields / ghLarsonNumberedFields_m (w S R δ T H L F r t) in M using Z :=
  ⟪∃ X C U P Q B τ, GhLarsonRawFields(w,R,T,H,L,F,r,X,C,U,P,Q,B,τ) ∧
    ∃ Qp Qc, GhLarsonConditionSyntax(X,T,H,L,F,P,Qp) ∧ GhLarsonPartitionSyntax(X,T,H,L,F,C,Qc) ∧
    ∃ tp tc α β ep er, GhLarsonNativeAddressValue(S,R,δ,P,Qp,tp) ∧
      GhLarsonNativeAddressValue(S,R,δ,C,Qc,tc) ∧ GhLarsonAddressTail(tp,α,ep) ∧
      GhLarsonAddressTail(tc,β,er) ∧ GhLarsonAtlasOutput(α,β,Q,B,τ,ep,er,t)⟫

set_predicate GhLarsonNativeCoordinate / ghLarsonNativeCoordinate_m (w S T H L F r t) in M using Z, J, Z.1 :=
  ⟪∃ R κ δ, baire_sat_l(w,R) ∧ Formula.satisfies_isCardinalSuccessor_iff(κ,w) ∧
    Formula.satisfies_isCardinalSuccessor_iff(δ,κ) ∧ GhLarsonNumberedFields(w,S,R,δ,T,H,L,F,r,t)⟫

noncomputable def ghLarsonNativeCoordinateSchema : UnarySchema 7 :=
  ⟨closedₛ ghLarsonNativeCoordinate_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) .newest⟩

theorem gh_larson_native_coordinate_schema_sat (w S T H L F r t : M.Domain) :
    ghLarsonNativeCoordinateSchema.denote ⟨fun i => [w,S,T,H,L,F,r].get i,fun _ => w⟩ t ↔
      GhLarsonNativeCoordinate Z w S T H L F r t := by
  simp only [ghLarsonNativeCoordinateSchema,schema_eval]
  exact ghLarsonNativeCoordinate_sat_l Z _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 2000000 in
theorem gh_larson_numbered_fields_exists_unique
    {w S R δ T H L F r ξ ν κ : M.Domain}
    (real : Baire_d J w R) (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (oν : M.IsOrdinal ν) (nodes : M.MemberSubset T ν)
    (inf : M.IsInfiniteCardinal J w κ) (wδ : M.mem w δ) (κδ : M.mem κ δ) (card : M.IsCardinal J δ)
    (reals : M.CardinalLessOrEqual J R κ)
    (power : ∃ A, M.IsPowerSetOf A κ ∧ M.CardinalLessOrEqual J A δ)
    (generator : ∃ y, M.mem y R ∧ GhLarsonNativeGenerator (M:=M) S y) :
    ∃ t, GhLarsonNumberedFields Z w S R δ T H L F r t ∧
      ∀ t', GhLarsonNumberedFields Z w S R δ T H L F r t' → t'=t := by
  obtain ⟨X,C,U,P,Q,B,τ,raw,fam,code⟩ := gh_larson_raw_fields_exists Z real oν nodes
  have rawRead := raw.2.2.2.2.2.2.1
  have xR : M.MemberSubset X R := fun x xx => ((raw.1 x).mp xx).1
  have realUse y (yr : M.mem y R) : Fn0_d w w y := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨Qp,QpOK,QpWO,oneP⟩ := gh_larson_condition_syntax_exists_unique Z real.1 oν nodes fam code
  obtain ⟨Qc,QcOK,QcWO,oneC⟩ := gh_larson_partition_syntax_exists_unique Z real.1 oν nodes fam
  obtain ⟨sizeP,sizeC⟩ := gh_larson_local_cardinal_bounds Z real.1 inf xR reals power fam code
  obtain ⟨tp,tpOK,oneTp⟩ :=
    gh_larson_native_addresses_of_size Z real.1 oξ sξ card wδ κδ realUse reals generator sizeP QpWO
  obtain ⟨tc,tcOK,oneTc⟩ :=
    gh_larson_native_addresses_of_size Z real.1 oξ sξ card wδ κδ realUse reals generator sizeC QcWO
  obtain ⟨α,ep,epRead,_,_,epBi⟩ := gh_larson_address_tail_exists Z tpOK
  obtain ⟨β,er,erRead,_,_,erBi⟩ := gh_larson_address_tail_exists Z tcOK
  have digit : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w := by
    intro p n m h
    obtain ⟨_,nw,mw,_⟩ := (rawRead p n m).mp h
    exact ⟨nw,mw⟩
  obtain ⟨t,out,unique⟩ := gh_larson_atlas_output_exists Z (fn0_of_function_l K epBi.1.1)
    (fn0_of_function_l K erBi.1.1) code.rowFn code.rowDomain digit
  refine ⟨t,⟨X,C,U,P,Q,B,τ,raw,Qp,Qc,QpOK,QcOK,tp,tc,α,β,ep,er,tpOK,tcOK,epRead,erRead,out⟩,?_⟩
  rintro t' ⟨X',C',U',P',Q',B',τ',raw',Qp',Qc',wp,wc,tp',tc',α',β',ep',er',htp,htc,hep,her,out'⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_larson_raw_fields_unique Z raw raw'
  obtain rfl := oneP Qp' wp
  obtain rfl := oneC Qc' wc
  obtain rfl := oneTp tp' htp
  obtain rfl := oneTc tc' htc
  obtain ⟨rfl,rfl⟩ := gh_larson_address_tail_unique Z epRead hep
  obtain ⟨rfl,rfl⟩ := gh_larson_address_tail_unique Z erRead her
  exact unique t' out'

theorem gh_larson_native_coordinate_exists_unique
    {w S R T H L F r ξ ν κ δ : M.Domain}
    (real : Baire_d J w R) (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (oν : M.IsOrdinal ν) (nodes : M.MemberSubset T ν)
    (inf : M.IsInfiniteCardinal J w κ)
    (κcard : M.IsCardinalSuccessor J κ w) (δcard : M.IsCardinalSuccessor J δ κ)
    (reals : M.CardinalLessOrEqual J R κ)
    (power : ∃ A, M.IsPowerSetOf A κ ∧ M.CardinalLessOrEqual J A δ)
    (generator : ∃ y, M.mem y R ∧ GhLarsonNativeGenerator (M:=M) S y) :
    ∃ t, GhLarsonNativeCoordinate Z w S T H L F r t ∧
      ∀ t', GhLarsonNativeCoordinate Z w S T H L F r t' → t'=t := by
  obtain ⟨t,data,uniq⟩ := gh_larson_numbered_fields_exists_unique Z real oξ sξ oν nodes inf
    (δcard.1.1.transitive κ δcard.2.1 w κcard.2.1) δcard.2.1 δcard.1 reals power generator
  refine ⟨t,⟨R,κ,δ,real,κcard,δcard,data⟩,?_⟩
  rintro u ⟨R',κ',δ',real',κcard',δcard',data'⟩
  obtain rfl := Z.1.eq_of_same_members R' R fun x => (real'.2 x).trans (real.2 x).symm
  obtain ⟨κ₀,_,sameκ⟩ := ZF.cardinalSuccessor_existsUnique Z J (real.1.isOrdinal K)
  have k : κ'=κ := (sameκ _ κcard').trans (sameκ _ κcard).symm
  subst κ'
  obtain ⟨δ₀,_,sameδ⟩ := ZF.cardinalSuccessor_existsUnique Z J κcard.1.1
  have d : δ'=δ := (sameδ _ δcard').trans (sameδ _ δcard).symm
  subst δ'
  exact uniq u data'

#print axioms gh_larson_native_coordinate_exists_unique

set_option maxHeartbeats 2400000 in
/-- Recover the true chart and actual two inverse address graphs from
a value of the native formula. The raw and numbered relations are
identified by their uniqueness theorems, not rebuilt with new
unrelated addresses. -/
theorem gh_larson_native_coordinate_decode {w S T H L F r t ν : M.Domain}
    (ord : M.IsOrdinal ν) (nodes : M.MemberSubset T ν)
    (native : GhLarsonNativeCoordinate Z w S T H L F r t) :
    ∃ R κ δ X C U P Q B τ α β ep er A Q' B' τ',
      Baire_d J w R ∧ M.IsCardinalSuccessor J κ w ∧ M.IsCardinalSuccessor J δ κ ∧
      GhLarsonRawFields Z w R T H L F r X C U P Q B τ ∧
      GhLarsonLocalFamily Z w X T H L F C ∧ GhLarsonPartitionForcing Z w X C U P Q B ∧
      M.IsOrdinal α ∧ M.IsOrdinal β ∧ M.IsSetBijectionFromTo J ep α P ∧ M.IsSetBijectionFromTo J er β C ∧
      M.IsUnionOfTwo A α β ∧ M.IsOrdinal A ∧ M.MemberSubset A δ ∧ (∃ a, M.mem a A) ∧
      GhLarsonOrdinalRelabel (M:=M) w α β P C Q B τ ep er Q' B' τ' ∧
      M.IsSetFunction J B' ∧ M.IsDomainOf J β B' ∧ GhLarsonAtlasTuple (M:=M) t A α Q' B' τ' ep := by
  obtain ⟨R,κ,δ,real,kcard,dcard,X,C,U,P,Q,B,τ,raw,Qp,Qc,_,_,tp,tc,α,β,ep,er,
    pc,rc,epRead,erRead,A,Q',B',τ',aA,numbered,pack⟩ := native
  obtain ⟨X₀,C₀,U₀,P₀,Q₀,B₀,τ₀,raw₀,fam,force⟩ := gh_larson_raw_fields_exists Z real ord nodes
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_larson_raw_fields_unique Z raw raw₀
  obtain ⟨α₀,ep₀,pRead,oa,ad,epBi⟩ := gh_larson_address_tail_exists Z pc
  obtain ⟨β₀,er₀,rRead,ob,bd,erBi⟩ := gh_larson_address_tail_exists Z rc
  obtain ⟨rfl,rfl⟩ := gh_larson_address_tail_unique Z epRead pRead
  obtain ⟨rfl,rfl⟩ := gh_larson_address_tail_unique Z erRead rRead
  have read : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a := raw.2.2.2.2.2.2.1
  obtain ⟨J₀,B₀,H₀,code,rel,bFn,bDom⟩ :=
    gh_larson_ordinal_code_native_exists Z (fn0_of_function_l K epBi.1.1) (fn0_of_function_l K erBi.1.1)
      force.rowFn force.rowDomain (fun p n m h =>
        let r := (read p n m).mp h
        ⟨r.2.1,r.2.2.1⟩)
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_ordinal_code_native_unique Z numbered code
  have aOrd : M.IsOrdinal A := by
    have incl {a b : M.Domain} (h : M.MemberSubset a b) (eq : M.IsUnionOfTwo A a b) : A=b :=
      Z.1.eq_of_same_members A b fun x => (eq x).trans ⟨fun hx => hx.elim (h x) id,Or.inr⟩
    rcases KP.ordinal_trichotomy_l K oa ob with same|ab|ba
    · exact (incl (fun _ h => same ▸ h) aA).symm ▸ ob
    · exact (incl (ob.transitive.memberSubset ab) aA).symm ▸ ob
    · exact (incl (oa.transitive.memberSubset ba) (fun x => (aA x).trans or_comm)).symm ▸ oa
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨j,jC,_⟩ := fam.digit o ow
  obtain ⟨i,iβ,_⟩ := erBi.2 j jC
  exact ⟨R,κ,δ,X,C,U,P,Q,B,τ,α,β,ep,er,A,Q',B',τ',real,kcard,dcard,raw,fam,force,oa,ob,
    epBi,erBi,aA,aOrd,fun a aa => ((aA a).mp aa).elim (ad a) (bd a),⟨i,(aA i).mpr (.inr iβ)⟩,
    rel,bFn,bDom,pack⟩

#print axioms gh_larson_native_coordinate_decode

end UltimateL.Intro.RankMarker
