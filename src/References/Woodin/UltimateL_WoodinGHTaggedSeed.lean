import UltimateL_WoodinGHHodConcentration
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalDefinition

/-! Encode the two parameters A and the entire real space by one
tagged set of reals. Its finite sequences are real-codeable even
in models with nonstandard natural numbers. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge InnerModel.Relative

set_predicate GhTagged / ghTagged_m (ω R d A B) in M using Z, Z.1, J :=
  ⟪∀ r, r ∈ B ↔ r ∈ R ∧ ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ (GhFlag(d,y) ↔ x ∈ A)⟫

set_predicate GhUntag / ghUntag_m (ω d B A) in M using Z, Z.1, J :=
  ⟪∀ x, x ∈ A ↔ ∃ r ∈ B, ∃ y, GhSplit(ω,r,x,y) ∧ GhFlag(d,y)⟫

set_predicate GhHead / ghHead_m (ω r x) in M using Z, Z.1, J :=
  ⟪∃ y, GhSplit(ω,r,x,y)⟫

variable {b : Basis M} {R A B ω d : M.Domain} (basis : b.Valid Z R)

include Z in
theorem gh_tag_exists (ω R d A : M.Domain) : ∃ B, GhTagged Z ω R d A B := by
  obtainₛ B,h := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ (GhFlag(d,y) ↔ x ∈ A)⟫ using J
  exact ⟨B,h⟩

include Z in
theorem gh_tag_ob (h : GhTagged Z ω R d A B) {p : M.Domain}
    (wo : M.IsOrdinal ω) (ro : Od_d R) (o : M.IsOrdinal d) (a : Ob_d p A) :
    Ob_d p B := by
  let φ : UnarySchema 4 := ⟨closedₛ ghTagged_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,R,d,A].get i,fun _ => R⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p wo) (Fin.cases (ob_of_od_l Z p ro)
    (Fin.cases (ob_ordinal_l Z p o) (Fin.cases a (fun i => i.elim0)))))
  intro C
  have law : φ.denote ρ C ↔ GhTagged Z ω R d A C := by
    simp only [schema_eval,φ,ghTagged_sat_l Z]
    rfl
  exact law.trans ⟨fun k => Z.1.eq_of_same_members _ _ fun x => (k x).trans (h x).symm,fun e => e.symm ▸ h⟩

include basis in
theorem gh_tag_generates (sub : M.MemberSubset A R) (h : GhTagged Z b.w R b.d A B) :
    Op_d B A ∧ ∀ x, M.mem x R → Op_d B x := by
  have ow := basis.reals.1.isOrdinal K
  have get x (xr : M.mem x R) : ∃ r, M.mem r B ∧ ∃ y, GhSplit Z b.w r x y ∧
      (GhFlag (M := M) b.d y ↔ M.mem x A) := by
    obtain ⟨y,yr,flag⟩ := gh_choose_flag Z basis (M.mem x A)
    obtain ⟨r,rr,sp⟩ := gh_split_pair Z basis.reals xr yr
    exact ⟨r,(h r).mpr ⟨rr,x,xr,y,yr,sp,flag⟩,y,sp,flag⟩
  have recover : GhUntag Z b.w b.d B A := by
    intro x
    constructor
    · intro xa
      obtain ⟨r,rb,y,sp,flag⟩ := get x (sub x xa)
      exact ⟨r,rb,y,sp,flag.mpr xa⟩
    · rintro ⟨r,rb,y,sp,f⟩
      obtain ⟨_,_,_,_,_,sp',flag⟩ := (h r).mp rb
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 sp sp'
      exact flag.mp f
  constructor
  · let φ : UnarySchema 3 := ⟨closedₛ ghUntag_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env M 3 := ⟨fun i => [b.w,b.d,B].get i,fun _ => B⟩
    apply oa_unique_l Z true B φ ρ (Fin.cases (oa_ordinal_l Z true B ow)
      (Fin.cases (oa_ordinal_l Z true B (ow.mem basis.digit))
        (Fin.cases (oa_parameter_l Z true B) (fun i => i.elim0))))
    intro C
    have law : φ.denote ρ C ↔ GhUntag Z b.w b.d B C := by
      simp only [schema_eval,φ,ghUntag_sat_l Z]
      rfl
    exact law.trans ⟨fun k => Z.1.eq_of_same_members _ _ fun x => (k x).trans (recover x).symm,
      fun e => e.symm ▸ recover⟩
  · intro x xr
    obtain ⟨r,rb,y,sp,_⟩ := get x xr
    let φ : UnarySchema 2 := ⟨closedₛ ghHead_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [b.w,r].get i,fun _ => r⟩
    apply oa_unique_l Z true B φ ρ (Fin.cases (oa_ordinal_l Z true B ow)
      (Fin.cases (op_member_l Z rb) (fun i => i.elim0)))
    intro z
    have law : φ.denote ρ z ↔ GhHead Z b.w r z := by
      simp only [schema_eval,φ,ghHead_sat_l Z]
      rfl
    exact law.trans ⟨fun ⟨_,k⟩ => (gh_split_eq Z basis.reals.1 k sp).1,fun e => e.symm ▸ ⟨y,sp⟩⟩

set_predicate GhNamedPair / ghNamedPair_m (p A R) in M :=
  ⟪∀ y, y ∈ p ↔ GhEqual(y,A) ∨ GhEqual(y,R)⟫

include Z in
theorem gh_op_seed {S : M.Domain} (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (a : Op_d B A) (every : ∀ x, M.mem x R → Op_d B x) :
    Op_d B S ∧ ∀ x, M.mem x S → Op_d B x := by
  have lift {x} (od : Od_d (M := M) x) : Op_d B x := oa_of_ob_l Z true (ob_of_od_l Z B od)
  have ro := lift (gh_baire_od Z real)
  obtain ⟨p,hp,tc⟩ := seed
  have po : Op_d B p := by
    let φ : UnarySchema 2 := ⟨closedₛ ghNamedPair_m .newest (.bound 1) (.bound 2)⟩
    let ρ : Env M 2 := ⟨fun i => [A,R].get i,fun _ => R⟩
    apply oa_unique_l Z true B φ ρ (Fin.cases a (Fin.cases ro (fun i => i.elim0)))
    intro y
    have law : φ.denote ρ y ↔ Pair_d M y A R := by
      simp only [schema_eval,φ,ghNamedPair_sat_l Z.1]
      rfl
    exact law.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun t => (h t).trans (hp t).symm,
      fun e => e.symm ▸ hp⟩
  constructor
  · let φ : UnarySchema 1 := ⟨closedₛ tc_m (.bound 1) .newest⟩
    let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
    exact oa_unique_l Z true B φ ρ (fun _ => po) (fun y =>
      (tc_sat_l (ρ.push y) (.bound 1) .newest).trans
        ⟨fun h => tc_unique_l Z.1 h tc,fun e => e.symm ▸ tc⟩)
  let w : (hod_model_l Z).Domain := ⟨ω,hod_ordinal_l Z (real.1.isOrdinal K)⟩
  let W := ZFC.models_zf_l (hod_zfc Z)
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct W (kp_pair_l (ZF.modelsKP W)) w w
  let e := ghHodIncl Z
  have up := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full prod
  obtain ⟨T,tr,qt,all⟩ := Q.property
  obtainₛ U,u := ⟪T ∪ R⟫
  obtainₛ V,v := ⟪U ∪ p⟫
  obtainₛ D,h := ⟪V ∪ {p}⟫
  have law y : M.mem y D ↔ ((M.mem y T ∨ M.mem y R) ∨ y = A ∨ y = R) ∨ y = p := by
    rw [h,v,u,hp]
  have td : M.TransitiveSet D := by
    intro y yd x xy
    apply (law x).mpr
    rcases (law y).mp yd with ((yt|yr)|rfl|rfl)|rfl
    · exact .inl (.inl (.inl (tr _ yt _ xy)))
    · exact .inl (.inl (.inl (tr _ qt x ((up x).mpr
        ((fn0_of_function_l K ((real.2 y).mp yr)).1 x xy)))))
    · exact .inl (.inl (.inr (sub x xy)))
    · exact .inl (.inl (.inr xy))
    · exact .inl (.inr ((hp x).mp xy))
  intro x xs
  rcases (law x).mp (tc.2.2 D td ((law p).mpr (.inr rfl)) x xs) with ((xt|xr)|rfl|rfl)|rfl
  · exact lift (all x xt)
  · exact every x xr
  · exact a
  · exact ro
  · exact po

include basis in
theorem gh_tagged_constructible {S x : M.Domain} (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (tag : GhTagged Z b.w R b.d A B) (lx : La_d S x) :
    Op_d B x := by
  obtain ⟨a,all⟩ := gh_tag_generates Z basis sub tag
  obtain ⟨s,base⟩ := gh_op_seed Z basis.reals sub seed a all
  obtain ⟨_,_,lev,hx⟩ := lx
  exact ja_op_l Z lev.1 s base lev.2 x hx

#print axioms gh_tag_exists
#print axioms gh_tag_ob
#print axioms gh_tag_generates
#print axioms gh_op_seed
#print axioms gh_tagged_constructible
end UltimateL.Intro.RankMarker
