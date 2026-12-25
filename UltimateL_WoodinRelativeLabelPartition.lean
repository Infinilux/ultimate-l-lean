import UltimateL_Intro_NestedJensen
import UltimateL_RelativeTrace
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Recode the actual outer label support from class numbers in the
inner model.  The wellordering of the quotient is a mathematical input,
not an axiom.  The construction never chooses a representative real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
open LargeCardinal
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate RelativeClassEq / relativeClassEq_m (a b) in M :=
  ⟪a = b⟫

private theorem relative_class_numbers_lt_theta {R A S θ ρ q : M.Domain}
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    (ord : M.IsOrdinal ρ) (named : La_d S q)
    (qf : M.IsSetFunctionFromTo J q R ρ) (qo : M.IsSetSurjectiveOnto J q R ρ) :
    M.mem ρ θ := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  let r := seed.real Z
  let a : N.Domain := ⟨ρ,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive ord⟩
  let u : N.Domain := ⟨q,named⟩
  have ao : N.IsOrdinal a := (image_ordinal_kp_iff_l e.map e.inj e.full k K).mpr ord
  have uf := fn0_function_l k ((rq_fn_image_l W Z e.map e.inj e.full r a u).mpr
      (fn0_of_function_l K qf))
  have onto : N.IsSetSurjectiveOnto I u r a := by
    intro y ya
    obtain ⟨b,br,by'⟩ := qo y.val ya
    obtain ⟨c,cr,rfl⟩ := (e.full r b).mp br
    exact ⟨c,cr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 c y u).mpr by'⟩
  obtain ⟨δ,rfl,th⟩ := rel
  have nsub : ¬ N.MemberSubset δ a := by
    intro sub
    obtain ⟨d,dt⟩ := th.2.1.1
    obtainₛ (point) F,fn,read := ⟪x ∈ r ↦ y ∈ δ |
      (rd_entry0_sat_l(x,y,u) ∧ y ∈ δ) ∨
      (RelativeClassEq(y,d) ∧ ¬ ∃ j ∈ δ, rd_entry0_sat_l(x,j,u))⟫ using I
    case value =>
      intro x _
      by_cases h : ∃ j, N.mem j δ ∧ Rd_entry_d x j u
      · obtain ⟨j,jd,xj⟩ := h
        exact ⟨j,jd,.inl ⟨xj,jd⟩,fun z hz => uf.1.2 _ _ _ xj
          (hz.resolve_right (fun z' => z'.2 ⟨j,jd,xj⟩)).1⟩
      · exact ⟨d,dt,.inr ⟨(fun _ => Iff.rfl),h⟩,fun z hz =>
          (W.1.eq_of_same_members _ _ (hz.resolve_left
            (fun z' => h ⟨z,z'.2,z'.1⟩)).1).symm⟩
    apply th.2.1.2
    refine ⟨F,fn,?_⟩
    intro y yd
    obtain ⟨x,xr,xy⟩ := onto y (sub y yd)
    exact ⟨x,xr,(read x y).mpr ⟨xr,.inl ⟨xy,yd⟩⟩⟩
  have small : N.mem a δ := by
    rcases KP.ordinal_trichotomy_l k ao th.1 with eq|lt|gt
    · exact (nsub (eq ▸ fun _ => id)).elim
    · exact lt
    · exact (nsub (ao.transitive.memberSubset gt)).elim
  exact e.mem.mpr small

/-- Ordinal numbers of a partition finer than the label fibres can be in
any order.  Pick the least number of a class meeting each fibre. -/
theorem gh_relative_support_from_native_class_numbers
    {R A S θ P ρ h q : M.Domain}
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    (ord : M.IsOrdinal ρ)
    (named : La_d S q)
    (qf : M.IsSetFunctionFromTo J q R ρ) (qo : M.IsSetSurjectiveOnto J q R ρ)
    (onto : ∀ p, M.mem p P → ∃ a, M.mem a R ∧ Rd_entry_d a p h)
    (refines : ∀ a b p p' i, Rd_entry_d a i q → Rd_entry_d b i q →
      Rd_entry_d a p h → Rd_entry_d b p' h → p = p') :
    M.mem ρ θ ∧ M.CardinalLessOrEqual J P ρ := by
  have lt := relative_class_numbers_lt_theta Z seed rel ord named qf qo
  obtainₛ (point) j,jf,read := ⟪p ∈ P ↦ i ∈ ρ |
    (∃ a ∈ R, rd_entry0_sat_l(a,p,h) ∧ rd_entry0_sat_l(a,i,q)) ∧
      (∀ k ∈ i, ¬ ∃ b ∈ R, rd_entry0_sat_l(b,p,h) ∧ rd_entry0_sat_l(b,k,q))⟫ using J
  case value =>
    intro p pp
    obtainₛ I,cut := ⟪i ∈ ρ | ∃ a ∈ R, rd_entry0_sat_l(a,p,h) ∧ rd_entry0_sat_l(a,i,q)⟫ using J
    obtain ⟨a,ar,ap⟩ := onto p pp
    obtain ⟨i,ir,ai⟩ := qf.2.2 a ar
    obtain ⟨m,mi,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ir,a,ar,ap,ai⟩⟩
    obtain ⟨mr,hit⟩ := (cut m).mp mi
    have least k (km : M.mem k m) (hk : ∃ b, M.mem b R ∧ Rd_entry_d b p h ∧ Rd_entry_d b k q) : False :=
      min k ((cut k).mpr ⟨ord.transitive m mr k km,hk⟩) km
    refine ⟨m,mr,⟨hit,least⟩,?_⟩
    rintro u ⟨uh,umin⟩
    have ur : M.mem u ρ := by
      obtain ⟨b,_,_,bu⟩ := uh
      exact qf.output_mem_of_pairMember bu
    rcases ord.compare_eq_l Z.1 mr ur with eq|mu|um
    · exact eq
    · exact (umin m mu hit).elim
    · exact (least u um uh).elim
  refine ⟨lt,j,jf,?_⟩
  intro p p' i pi p'i
  obtain ⟨_,⟨a,_,ap,ai⟩,_⟩ := (read p i).mp pi
  obtain ⟨_,⟨b,_,bp',bi⟩,_⟩ := (read p' i).mp p'i
  exact refines a b p p' i ai bi ap bp'

#print axioms gh_relative_support_from_native_class_numbers
end UltimateL.Intro.RankMarker
