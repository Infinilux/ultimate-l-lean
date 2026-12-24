import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal
import UltimateL_WoodinGHLarsonGroupedAddresses

/-! A canonical native syntax order from one fixed parameter. If
every element of X is OD from b, compare their least genuine ordinal
definition codes. The resulting scoped relation is an actual set and
is uniquely definable from b and X, without any generator real. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonFirstODCode / ghLarsonFirstODCode_m (b x i) in M using Z.1,K,J :=
  ⟪KP.ord0_sat_l(i) ∧ ob_eval_sat_l(i,b,x) ∧ ∀ j ∈ i, ¬ ob_eval_sat_l(j,b,x)⟫

theorem gh_larson_first_od_code_unique {b x i j : M.Domain}
    (hi : GhLarsonFirstODCode Z b x i) (hj : GhLarsonFirstODCode Z b x j) : i=j := by
  rcases KP.ordinal_trichotomy_l K hi.1 hj.1 with eq|ij|ji
  · exact eq
  · exact (hj.2.2 i ij hi.2.1).elim
  · exact (hi.2.2 j ji hj.2.1).elim

theorem gh_larson_first_od_code_exists {b x : M.Domain} (ob : Ob_d b x) : ∃ i, GhLarsonFirstODCode Z b x i := by
  obtain ⟨i,code⟩ := (ob_code_l J Z).mp ob
  have oi := code.elim fun _ h => od_eval_ordinal_l J Z h.1
  let φ : UnarySchema 2 := ⟨closedₛ ob_eval_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => x),fun _ => b⟩
  have read j : φ.denote ρ j ↔ Ob_eval_d J j b x := by
    simp only [φ,schema_read]
    exact ob_eval_sat_l J Z.1 _ _ _ _
  obtain ⟨j,oj,jcode,min⟩ := ZF.ordinal_min_l Z φ ρ oi ((read i).mpr code)
  exact ⟨j,oj,(read j).mp jcode,fun k kj fk => min k kj ((read k).mpr fk)⟩

set_predicate GhLarsonODLess / ghLarsonODLess_m (b x y) in M using Z :=
  ⟪∃ i j, GhLarsonFirstODCode(b,x,i) ∧ GhLarsonFirstODCode(b,y,j) ∧ i ∈ j⟫

set_predicate GhLarsonODSyntaxOrder / ghLarsonODSyntaxOrder_m (b X Q) in M using Z,Z.1,J :=
  ⟪(Formula.satisfies_isRelation_iff(Q) ∧ (∀ x y, rd_entry0_sat_l(x,y,Q) → x ∈ X ∧ y ∈ X)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,Q) ↔ x ∈ X ∧ y ∈ X ∧ GhLarsonODLess(b,x,y))⟫

private set_predicate GhLarsonODUsed / ghLarsonODUsed_m (b D i) in M using Z :=
  ⟪∃ x ∈ D, GhLarsonFirstODCode(b,x,i)⟫

theorem gh_larson_od_syntax_order_exists_unique {b X : M.Domain}
    (definable : ∀ x, M.mem x X → Ob_d b x) :
    ∃ Q, GhLarsonODSyntaxOrder Z b X Q ∧ M.IsSetCodedWellOrder J Q X ∧
      ∀ Q', GhLarsonODSyntaxOrder Z b X Q' → Q'=Q := by
  let φ : BinarySchema 1 := ⟨closedₛ ghLarsonODLess_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  have read x y : φ.denote ρ x y ↔ GhLarsonODLess Z b x y := by
    simp only [φ,schema_read]
    exact ghLarsonODLess_sat_l Z _ _ _ _
  obtain ⟨Q,qQ,edges⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ X
  have edge x y : Rd_entry_d x y Q ↔ M.mem x X ∧ M.mem y X ∧ GhLarsonODLess Z b x y :=
    (edges x y).trans (and_congr_right fun _ => and_congr_right fun _ => read x y)
  have precise {x y i j} (xX : M.mem x X) (yX : M.mem y X)
      (ix : GhLarsonFirstODCode Z b x i) (jy : GhLarsonFirstODCode Z b y j) :
      Rd_entry_d x y Q ↔ M.mem i j := by
    refine (edge x y).trans ⟨?_,fun ij => ⟨xX,yX,i,j,ix,jy,ij⟩⟩
    rintro ⟨_,_,u,v,xu,yv,uv⟩
    exact (gh_larson_first_od_code_unique Z xu ix) ▸ (gh_larson_first_od_code_unique Z yv jy) ▸ uv
  have idx x (xX : M.mem x X) := gh_larson_first_od_code_exists Z (definable x xX)
  refine ⟨Q,⟨qQ,edge⟩,⟨⟨qQ.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩,?_⟩
  · intro x xX xx
    obtain ⟨i,ix⟩ := idx x xX
    exact KP.mem_irrefl_d K i ((precise xX xX ix ix).mp xx)
  · intro x xX y yX z zX xy yz
    obtain ⟨i,ix⟩ := idx x xX
    obtain ⟨j,jy⟩ := idx y yX
    obtain ⟨k,kz⟩ := idx z zX
    exact (precise xX zX ix kz).mpr (kz.1.transitive j ((precise yX zX jy kz).mp yz) i
      ((precise xX yX ix jy).mp xy))
  · intro x xX y yX
    obtain ⟨i,ix⟩ := idx x xX
    obtain ⟨j,jy⟩ := idx y yX
    rcases KP.ordinal_trichotomy_l K ix.1 jy.1 with rfl|ij|ji
    · have eq := ob_eval_unique_l J Z ix.2.1 jy.2.1
      exact .inl (fun u => by rw [eq])
    · exact .inr (.inl ((precise xX yX ix jy).mpr ij))
    · exact .inr (.inr ((precise yX xX jy ix).mpr ji))
  · rintro D dx ⟨x,xD⟩
    obtain ⟨i,ix⟩ := idx x (dx x xD)
    let ψ : UnarySchema 2 := ⟨closedₛ ghLarsonODUsed_m (.bound 1) (.bound 2) .newest⟩
    let η : Env M 2 := ⟨Fin.cases b (fun _ => D),fun _ => b⟩
    have sat j : ψ.denote η j ↔ GhLarsonODUsed Z b D j := by
      simp only [ψ,schema_read]
      exact ghLarsonODUsed_sat_l Z _ _ _ _
    obtain ⟨j,_,useJ,min⟩ := ZF.ordinal_min_l Z ψ η ix.1 ((sat i).mpr ⟨x,xD,ix⟩)
    obtain ⟨a,aD,ja⟩ := (sat j).mp useJ
    refine ⟨a,aD,fun y yD => ?_⟩
    obtain ⟨k,ky⟩ := idx y (dx y yD)
    rcases KP.ordinal_trichotomy_l K ja.1 ky.1 with rfl|jk|kj
    · have eq := ob_eval_unique_l J Z ja.2.1 ky.2.1
      exact .inl (fun u => by rw [eq])
    · exact .inr ((precise (dx a aD) (dx y yD) ja ky).mpr jk)
    · exact (min k kj ((sat k).mpr ⟨y,yD,ky⟩)).elim
  · rintro Q' ⟨r',e'⟩
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro h
      obtain ⟨a,b',pair⟩ := r'.1 p h
      obtain ⟨q,pair',qp⟩ := (edge a b').mpr ((e' a b').mp ⟨p,pair,h⟩)
      exact J.unique pair' pair ▸ qp
    · intro h
      obtain ⟨a,b',pair⟩ := qQ.1 p h
      obtain ⟨q,pair',qp⟩ := (e' a b').mpr ((edge a b').mp ⟨p,pair,h⟩)
      exact J.unique pair' pair ▸ qp

#print axioms gh_larson_first_od_code_unique
#print axioms gh_larson_first_od_code_exists
#print axioms gh_larson_od_syntax_order_exists_unique
end UltimateL.Intro.RankMarker
