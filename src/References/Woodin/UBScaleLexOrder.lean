import UBScaleLexAbsolute
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LexPrefixLT / lexPrefixLT_m (n Λ f g) in M :=
  ⟪∃ i ∈ n, PrefixAgreement(i,Λ,f,g) ∧
    ∃ a ∈ Λ, ∃ b ∈ Λ, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(i,b,g) ∧ a ∈ b⟫
theorem agreement_trans {n Λ f g h : M.Domain}
    (fg : PrefixAgreement n Λ f g) (gh : PrefixAgreement n Λ g h) :
    PrefixAgreement n Λ f h := fun i hi a ha ia=>gh i hi a ha (fg i hi a ha ia)
theorem agreement_mono {n m Λ f g : M.Domain} (sub : M.MemberSubset n m)
    (ag : PrefixAgreement m Λ f g) : PrefixAgreement n Λ f g :=
  fun i hi a ha ia=>ag i (sub i hi) a ha ia
include Z in
theorem agreement_symm {n df dg Λ f g : M.Domain}
    (nf : M.MemberSubset n df) (ff : Fn0_d df Λ f) (gf : Fn0_d dg Λ g)
    (ag : PrefixAgreement n Λ f g) : PrefixAgreement n Λ g f := by
  intro i hi a aΛ ia
  obtain ⟨b,bΛ,ib⟩ := ff.2.1 i (nf i hi)
  have eq := (fn0_function_l K gf).1.2 i b a (ag i hi b bΛ ib) ia
  exact eq ▸ ib
include Z in
theorem first_prefix_disagreement {n df dg Λ f g : M.Domain}
    (on : M.IsOrdinal n) (_nf : M.MemberSubset n df) (ng : M.MemberSubset n dg)
    (_ff : Fn0_d df Λ f) (gf : Fn0_d dg Λ g)
    (bad : ¬ PrefixAgreement n Λ f g) :
    ∃ i, M.mem i n ∧ PrefixAgreement i Λ f g ∧
      ∃ a b, M.mem a Λ ∧ M.mem b Λ ∧ Rd_entry_d i a f ∧ Rd_entry_d i b g ∧ a≠b := by
  have ne : ∃ i, M.mem i n ∧ ∃ a, M.mem a Λ ∧ Rd_entry_d i a f ∧ ¬Rd_entry_d i a g := by
    apply Classical.byContradiction
    intro none
    apply bad
    intro i hi a aΛ ia
    exact Classical.byContradiction (fun no=>none ⟨i,hi,a,aΛ,ia,no⟩)
  obtainₛ D,read := ⟪i ∈ n | ∃ a ∈ Λ, rd_entry0_sat_l(i,a,f) ∧ ¬rd_entry0_sat_l(i,a,g)⟫
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr hi⟩
  obtain ⟨jn,a,aΛ,ja,no⟩ := (read j).mp jD
  obtain ⟨b,bΛ,jb⟩ := gf.2.1 j (ng j jn)
  exact ⟨j,jn,(fun k kj c cΛ kc => Classical.byContradiction (fun bad=>
    min k ((read k).mpr ⟨on.transitive j jn k kj,c,cΛ,kc,bad⟩) kj)),
    a,b,aΛ,bΛ,ja,jb,fun eq=>no (eq.symm ▸ jb)⟩
include Z in
theorem lex_prefix_trichotomy {n df dg Λ f g : M.Domain}
    (on : M.IsOrdinal n) (oΛ : M.IsOrdinal Λ) (nf : M.MemberSubset n df) (ng : M.MemberSubset n dg)
    (ff : Fn0_d df Λ f) (gf : Fn0_d dg Λ g) :
      PrefixAgreement n Λ f g ∨ LexPrefixLT n Λ f g ∨ LexPrefixLT n Λ g f := by
  by_cases ag : PrefixAgreement n Λ f g
  · exact .inl ag
  obtain ⟨i,in',ag,a,b,aΛ,bΛ,ia,ib,ne⟩ := first_prefix_disagreement Z on nf ng ff gf ag
  rcases oΛ.compare_eq_l Z.1 aΛ bΛ with eq | lt | gt
  · exact (ne eq).elim
  · exact .inr (.inl ⟨i,in',ag,a,aΛ,b,bΛ,ia,ib,lt⟩)
  · exact .inr (.inr ⟨i,in',agreement_symm Z (fun j ji=>nf j (on.transitive i in' j ji)) ff gf ag,
      b,bΛ,a,aΛ,ib,ia,gt⟩)
include Z in
theorem lex_prefix_irrefl {n d Λ f : M.Domain} (ff : Fn0_d d Λ f) :
    ¬ LexPrefixLT n Λ f f := by
  rintro ⟨i,_,_,a,_,b,_,ia,ib,lt⟩
  have eq := (fn0_function_l K ff).1.2 i a b ia ib
  exact KP.mem_irrefl_d K a (eq.symm ▸ lt)
include Z in
theorem lex_prefix_trans {n df dg dh Λ f g h : M.Domain}
    (on : M.IsOrdinal n) (oΛ : M.IsOrdinal Λ)
    (nf : M.MemberSubset n df) (_ng : M.MemberSubset n dg) (_nh : M.MemberSubset n dh)
    (ff : Fn0_d df Λ f) (gf : Fn0_d dg Λ g) (_hf : Fn0_d dh Λ h)
    (fg : LexPrefixLT n Λ f g) (gh : LexPrefixLT n Λ g h) : LexPrefixLT n Λ f h := by
  obtain ⟨i,in',fg₀,a,aΛ,b,bΛ,ia,ib,ab⟩ := fg
  obtain ⟨j,jn,gh₀,c,cΛ,d,dΛ,jc,jd,cd⟩ := gh
  rcases on.compare_eq_l Z.1 in' jn with eq | lt | gt
  · subst j
    have eq := (fn0_function_l K gf).1.2 i b c ib jc
    exact ⟨i,in',agreement_trans fg₀ gh₀,a,aΛ,d,dΛ,ia,jd,(oΛ.mem dΛ).transitive b (eq.symm ▸ cd) a ab⟩
  · exact ⟨i,in',agreement_trans fg₀ (agreement_mono ((on.mem jn).transitive.memberSubset lt) gh₀),
      a,aΛ,b,bΛ,ia,gh₀ i lt b bΛ ib,ab⟩
  · have rev := agreement_symm Z (fun k ki=>nf k (on.transitive i in' k ki)) ff gf fg₀
    exact ⟨j,jn,agreement_trans (agreement_mono ((on.mem in').transitive.memberSubset gt) fg₀) gh₀,
      c,cΛ,d,dΛ,rev j gt c cΛ jc,jd,cd⟩
include Z in
theorem agreement_on_domain_eq {n Λ f g : M.Domain}
    (ff : Fn0_d n Λ f) (gf : Fn0_d n Λ g) (ag : PrefixAgreement n Λ f g) : f=g := by
  apply ff.ext_l Z.1 gf
  intro i hi
  obtain ⟨a,aΛ,ia⟩ := ff.2.1 i hi
  exact ⟨a,ia,ag i hi a aΛ ia⟩
#print axioms first_prefix_disagreement
#print axioms lex_prefix_trichotomy
#print axioms lex_prefix_trans
end UltimateL.HODSeat.UBScaleSource
