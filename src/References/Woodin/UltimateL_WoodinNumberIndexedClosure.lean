import UltimateL_WoodinHomStarEquality
import UltimateL_SteelCofinalHelpers

/-! # Countable-union composition of actual Baire certificates
The set of candidates is bounded by the internal powerset of the graph
carrier times the topology. An actual internal choice graph selects one
certificate per input index, and natural-number pairing gives one dense
sequence containing every chosen test. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Ub_local_certificate_d / ub_local_certificate_m (w R H X T f i z) in M :=
  ⟪∃ A F U, rd_entry0_sat_l(i,A,H) ∧ kpair0_sat_l(z,F,U) ∧ DenseSequence(w,T,F) ∧ U ∈ T ∧
    ∀ x ∈ X, ResidualPoint(w,T,F,x) →
      (x ∈ U ↔ ∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ r ∈ A)⟫

private set_predicate Ub_certificate_choice_d / ub_certificate_choice_m (w R H X T f C g i z) in M :=
  ⟪∃ U, (∀ q, q ∈ U ↔ q ∈ C ∧ Ub_local_certificate_d(w,R,H,X,T,f,i,q)) ∧ z ∈ U ∧ rd_entry0_sat_l(U,z,g)⟫

section
variable {pc : OrderedPairConvention} (J₀ : pc.Interpretation M)
private set_predicate Ub_paired_test_d / ub_paired_test_m (w H J k D) in M using J₀ :=
  ⟪∃ i ∈ w, ∃ n ∈ w, ∃ c F U, Np_d(J,i,n,k) ∧ rd_entry0_sat_l(i,c,H) ∧
    kpair0_sat_l(c,F,U) ∧ rd_entry0_sat_l(n,D,F)⟫
end

private set_predicate Ub_open_choice_d / ub_open_choice_m (w H U) in M :=
  ⟪∃ i ∈ w, ∃ c F, rd_entry0_sat_l(i,c,H) ∧ kpair0_sat_l(c,F,U)⟫

include CM in
/-- The countable union is indexed by an actual internal function graph,
not by an external sequence of subsets of the model's reals. -/
theorem ub_countable_union_of_graph {w R H Y : M.Domain}
    (hw : M.IsOmega w) (family : Fn0_d w Y H)
    (ub : ∀ i A, Rd_entry_d i A H → UniversalBaire (M:=M) w R A)
    {B : M.Domain} (out : ∀ x, M.mem x B ↔ ∃ i A, Rd_entry_d i A H ∧ M.mem x A) :
    UniversalBaire (M:=M) w R B := by
  let K := ZF.modelsKP Z
  intro X T f top cont
  obtain ⟨G,pair⟩ := ZF.exists_cartesianProduct Z I w T
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z G
  obtain ⟨C,cp⟩ := ZF.exists_cartesianProduct Z I P T
  obtain ⟨g,choose⟩ := ZFC.selector_l CM I C
  have existsC {i : M.Domain} (iw : M.mem i w) : ∃ c, M.mem c C ∧ Ub_local_certificate_d w R H X T f i c := by
    obtain ⟨A,_,iA⟩ := family.2.1 i iw
    obtain ⟨F,dense,U,ut,read⟩ := ub i A iA X T f top cont
    obtain ⟨p,code⟩ := I.total F U
    have fp : M.mem F P := (power F).mpr fun y hy => (pair y).mpr (dense.1.1 y hy)
    exact ⟨p,(cp p).mpr ⟨F,fp,U,ut,code⟩,A,F,U,iA,code,dense,ut,read⟩
  obtainₛ L, lf, entry := ⟪i ∈ w ↦ z ∈ C | Ub_certificate_choice_d(w,R,H,X,T,f,C,g,i,z)⟫ using I
  case total =>
    intro i iw
    obtainₛ S, ss := ⟪q ∈ C | Ub_local_certificate_d(w,R,H,X,T,f,i,q)⟫
    obtain ⟨z,zc,law⟩ := existsC iw
    obtain ⟨q,m,p,_⟩ := choose S (fun q hq => ((ss q).mp hq).1) ⟨z,(ss z).mpr ⟨zc,law⟩⟩
    exact ⟨q,S,ss,m,p⟩
  case unique =>
    rintro i iw x y ⟨S,ss,xS,sx⟩ ⟨V,vs,yV,vy⟩
    have same := Z.1.eq_of_same_members S V (fun q => (ss q).trans (vs q).symm)
    subst V
    obtain ⟨q,qc,law⟩ := existsC iw
    obtain ⟨a,_,_,uniq⟩ := choose S (fun q hq => ((ss q).mp hq).1) ⟨q,(ss q).mpr ⟨qc,law⟩⟩
    exact (uniq x xS sx).trans (uniq y yV vy).symm
  case bound =>
    rintro i z iw ⟨S,ss,m,_⟩
    exact ((ss z).mp m).1
  have picked {i z} (iz : Rd_entry_d i z L) : Ub_local_certificate_d w R H X T f i z := by
    obtain ⟨V,vs,m,_⟩ := ((entry i z).mp iz).2
    exact ((vs z).mp m).2
  have view {i c F U} (ic : Rd_entry_d i c L) (pair : KPair_d M c F U) :
      ∃ A, Rd_entry_d i A H ∧ DenseSequence w T F ∧ M.mem U T ∧
        ∀ x, M.mem x X → ResidualPoint w T F x →
          (M.mem x U ↔ ∃ r, M.mem r R ∧ Rd_entry_d x r f ∧ M.mem r A) := by
    obtain ⟨A,F',U',iA,code,ds,ut,read⟩ := picked ic
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
    exact ⟨A,iA,ds,ut,read⟩
  obtain ⟨Jc,digits⟩ := npair_exists_l I Z hw
  obtainₛ D, df, tests := ⟪k ∈ w ↦ V ∈ T | Ub_paired_test_d(w,L,Jc,k,V)⟫ using I
  case total =>
    intro k kw
    obtain ⟨i,n,iw,nw,pr⟩ := np_surj_l I digits kw
    obtain ⟨c,_,ic⟩ := lf.2.2 i iw
    obtain ⟨A,F,U,iA,cp,ds,ut,rd⟩ := picked ic
    obtain ⟨V,_,nV⟩ := ds.1.2.1 n nw
    exact ⟨V,i,iw,n,nw,c,F,U,pr,ic,cp,nV⟩
  case unique =>
    rintro k kw V V' ⟨i,iw,n,nw,c,F,U,pr,ic,cp,nV⟩ ⟨i',iw',n',nw',c',F',U',pr',ic',cp',nV'⟩
    obtain ⟨rfl,rfl⟩ := np_injective_l I digits pr pr'
    have qc := lf.1.2 i c c' ic ic'
    subst c'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cp'
    obtain ⟨_,_,ds,_,_⟩ := view ic cp
    exact (fn0_function_l K ds.1).1.2 n V V' nV nV'
  case bound =>
    rintro k V kw ⟨i,iw,n,nw,c,F,U,pr,ic,cp,nV⟩
    obtain ⟨_,_,ds,_,_⟩ := view ic cp
    exact (ds.1.bound_l nV).2
  have dense : DenseSequence w T D := by
    refine ⟨fn0_of_function_l K df,fun k kw V vt kV => ?_⟩
    obtain ⟨i,iw,n,nw,c,F,U,pr,ic,cp,nV⟩ := ((tests k V).mp kV).2
    obtain ⟨_,_,ds,_,_⟩ := view ic cp
    exact ds.2 n nw V vt nV
  have residual {x i c F U} (hx : ResidualPoint w T D x) (iw : M.mem i w)
      (ic : Rd_entry_d i c L) (cp : KPair_d M c F U) : ResidualPoint w T F x := by
    intro n nw V vt nV
    obtain ⟨k,kw,pr⟩ := np_total_l I digits iw nw
    have v : Ub_paired_test_d I w L Jc k V := ⟨i,iw,n,nw,c,F,U,pr,ic,cp,nV⟩
    exact hx k kw V vt ((tests k V).mpr ⟨kw,v⟩)
  obtainₛ S, opens := ⟪U ∈ T | Ub_open_choice_d(w,L,U)⟫
  obtain ⟨O,ot,openRead⟩ := top.2 S (fun U hU => ((opens U).mp hU).1)
  refine ⟨D,dense,O,ot,fun x xx hx => ⟨?_,?_⟩⟩
  · intro xo
    obtain ⟨U,oS,xU⟩ := (openRead x xx).mp xo
    obtain ⟨i,iw,c,F,ic,cp⟩ := ((opens U).mp oS).2
    obtain ⟨A,iA,_,_,law⟩ := view ic cp
    obtain ⟨r,rr,xr,ra⟩ := (law x xx (residual hx iw ic cp)).mp xU
    exact ⟨r,rr,xr,(out r).mpr ⟨i,A,iA,ra⟩⟩
  · rintro ⟨r,rr,xr,rb⟩
    obtain ⟨i,A,iA,ra⟩ := (out r).mp rb
    have iw := (family.bound_l iA).1
    obtain ⟨c,_,ic⟩ := lf.2.2 i iw
    obtain ⟨A',F,U,iA',cp,ds,ut,law⟩ := picked ic
    have eq := (fn0_function_l K family).1.2 i A A' iA iA'
    subst A'
    have xu := (law x xx (residual hx iw ic cp)).mpr ⟨r,rr,xr,ra⟩
    exact (openRead x xx).mpr ⟨U,(opens U).mpr ⟨ut,i,iw,c,F,ic,cp⟩,xu⟩


include CM in
/-- The dual ω-indexed universal quantifier, realized using an actual
internal graph of relative complements and the same union construction.
This does not quantify over arbitrary reals. -/
theorem ub_countable_intersection_of_graph {w R H Y : M.Domain}
    (real : Baire_d I w R) (family : Fn0_d w Y H)
    (ub : ∀ i A, Rd_entry_d i A H → UniversalBaire (M:=M) w R A)
    {B : M.Domain} (out : ∀ x, M.mem x B ↔ M.mem x R ∧
      ∀ i A, Rd_entry_d i A H → M.mem x A) :
    UniversalBaire (M:=M) w R B := by
  classical
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z R
  obtainₛ L, lf, entry := ⟪i ∈ w ↦ U ∈ P | ∃ A, rd_entry0_sat_l(i,A,H) ∧ Cm_d(R,A,U)⟫ using I
  case total =>
    intro i iw
    obtain ⟨A,_,iA⟩ := family.2.1 i iw
    obtain ⟨U,neg⟩ := cm_exists_l (ZF.modelsKP Z) R A
    exact ⟨U,A,iA,neg⟩
  case unique =>
    rintro i iw U V ⟨A,iA,nu⟩ ⟨A',iA',nv⟩
    have same := (fn0_function_l (ZF.modelsKP Z) family).1.2 i A A' iA iA'
    subst A'
    exact Z.1.eq_of_same_members U V (fun x => (nu x).trans (nv x).symm)
  case bound =>
    rintro i U iw ⟨A,iA,nu⟩
    exact (power U).mpr fun x hx => ((nu x).mp hx).1
  have choice {i U} (iu : Rd_entry_d i U L) :=
    ((entry i U).mp iu).2
  have wide i U (iu : Rd_entry_d i U L) : UniversalBaire (M:=M) w R U := by
    obtain ⟨A,iA,neg⟩ := choice iu
    exact ub_compl Z real (ub i A iA) (fun x xr => (neg x).trans (and_iff_right xr))
  obtainₛ S, join := ⟪x ∈ R | ∃ i U, rd_entry0_sat_l(i,U,L) ∧ x ∈ U⟫ using I
  have reads x : M.mem x S ↔ ∃ i U, Rd_entry_d i U L ∧ M.mem x U := by
    refine (join x).trans ⟨And.right,?_⟩
    rintro ⟨i,U,iu,xu⟩
    obtain ⟨A,iA,neg⟩ := choice iu
    exact ⟨((neg x).mp xu).1,i,U,iu,xu⟩
  have us := ub_countable_union_of_graph CM real.1 (fn0_of_function_l (ZF.modelsKP Z) lf) wide reads
  apply ub_compl Z real us
  intro x xr
  refine ((out x).trans (and_iff_right xr)).trans ⟨?_,?_⟩
  · rintro hall hs
    obtain ⟨i,U,iu,xu⟩ := (reads x).mp hs
    obtain ⟨A,iA,neg⟩ := choice iu
    exact ((neg x).mp xu).2 (hall i A iA)
  · intro no i A iA
    apply Classical.byContradiction
    intro ha
    have iw := (family.bound_l iA).1
    obtain ⟨U,_,iu⟩ := lf.2.2 i iw
    obtain ⟨A',iA',neg⟩ := choice iu
    have eq := (fn0_function_l (ZF.modelsKP Z) family).1.2 i A A' iA iA'
    subst A'
    exact no ((reads x).mpr ⟨i,U,iu,(neg x).mpr ⟨xr,ha⟩⟩)

#print axioms ub_countable_intersection_of_graph
#print axioms ub_countable_union_of_graph
end UltimateL.Sealing

namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z lev) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
local notation "Birth" => HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e)

include lev gen ground in
/-- Genuine bounded number quantifiers on canonical query outputs:
one internal sequence of Hom* sections gives both the existential
and universal section, with the exact intended full-generic semantics.
External countable lists which are not a set in the collapse are not
inputs to this theorem. -/
theorem hom_star_of_internal_natural_family
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R H Y : E.Domain} (real : Baire_d J (e.map w) R)
    (family : Fn0_d (e.map w) Y H) (members : ∀ i A, Rd_entry_d i A H → Birth A) :
    ∃ Aex Aall : E.Domain, Birth Aex ∧ Birth Aall ∧
      (∀ x, E.mem x Aex ↔ ∃ i B, Rd_entry_d i B H ∧ E.mem x B) ∧
      (∀ x, E.mem x Aall ↔ E.mem x R ∧ ∀ i B, Rd_entry_d i B H → E.mem x B) := by
  obtain ⟨Γ,top⟩ := topGamma_exists ZE (e.map w) R
  have law A := hom_star_iff_mem_gamma C lev gen e ground count pc sc hw wd real top A
  have wb i A (h : Rd_entry_d i A H) := (top A).mp ((law A).mp (members i A h))
  have extE := ZE.1
  have sepE : Sep_schema_d E := ZF.separates_l ZE
  obtainₛ Eset, eup := ⟪x ∈ R | ∃ i B, rd_entry0_sat_l(i,B,H) ∧ x ∈ B⟫ using J
  obtainₛ All, all := ⟪x ∈ R | ∀ i B, rd_entry0_sat_l(i,B,H) → x ∈ B⟫ using J
  have yes x : E.mem x Eset ↔ ∃ i B, Rd_entry_d i B H ∧ E.mem x B := by
    refine (eup x).trans ⟨And.right,?_⟩
    rintro ⟨i,B,ib,xb⟩
    exact ⟨(wb i B ib).1 x xb,i,B,ib,xb⟩
  exact ⟨Eset,All,(law Eset).mpr ((top Eset).mpr
    ⟨fun x hx => ((eup x).mp hx).1,ub_countable_union_of_graph CE real.1 family (fun i A hi => (wb i A hi).2) yes⟩),
    (law All).mpr ((top All).mpr
      ⟨fun x hx => ((all x).mp hx).1,ub_countable_intersection_of_graph CE real family (fun i A hi => (wb i A hi).2) all⟩),
    yes,all⟩

#print axioms hom_star_of_internal_natural_family
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
