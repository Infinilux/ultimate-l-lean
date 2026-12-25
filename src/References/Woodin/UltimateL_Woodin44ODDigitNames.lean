import UltimateL_Woodin44ODCodedGeneric
import UltimateL_WoodinGHLowDefinition

/-! Genuine relative-HOD names for digit cylinders of the Baire
real, not a collection of arbitrary maximal antichains in an outer
universe. Their local minimum OD indices are exactly those read by
each point-generic. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjCylinder / ghCjCylinder_m (R n m A) in M using (Extensional M) :=
  ⟪∀ y, y ∈ A ↔ y ∈ R ∧ rd_entry0_sat_l(n,m,y)⟫

set_predicate GhCjDigitCode / ghCjDigitCode_m (p R n m c) in M using Z, Z.1, J :=
  ⟪∃ A, GhCjCylinder(R,n,m,A) ∧ GhCjODMin(p,A,c)⟫

include Z
theorem gh_cj_digit_cylinder {w R p I₀ n m : M.Domain} (real : Baire_d J w R)
    (codes : GhCjCodePool Z p R I₀) (hn : M.mem n w) (hm : M.mem m w) :
    ∃ c, M.mem c I₀ ∧ GhCjDigitCode Z p R n m c ∧
      ∀ d, GhCjDigitCode Z p R n m d → d=c := by
  obtainₛ A,ar := ⟪x ∈ R | rd_entry0_sat_l(n,m,x)⟫
  have oa : Ob_d p A := by
    let φ : UnarySchema 3 := ⟨closedₛ ghCjCylinder_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env M 3 := ⟨fun i => [R,n,m].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_of_od_l Z p (gh_baire_od Z real))
      (Fin.cases (ob_ordinal_l Z p ((real.1.isOrdinal K).mem hn))
      (Fin.cases (ob_ordinal_l Z p ((real.1.isOrdinal K).mem hm)) (fun i => i.elim0))))
    intro V
    have sat : φ.denote ρ V ↔ GhCjCylinder (M:=M) R n m V := by
      simp only [φ,schema_eval,ghCjCylinder_sat_l Z.1]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members V A fun r => (h r).trans (ar r).symm,
      fun e => e.symm ▸ ar⟩
  obtain ⟨y,fy,cy⟩ := ZF.exists_constantFunction Z J (source:=w) hm
  have ya := (ar y).mpr ⟨(real.2 y).mpr fy,(cy n m).mpr ⟨hn,rfl⟩⟩
  obtain ⟨c,ac⟩ := gh_cj_od_minimum Z oa
  have cI := (codes c).mpr ⟨A,⟨oa,fun y hy => ((ar y).mp hy).1,y,ya,ya⟩,ac⟩
  refine ⟨c,cI,⟨A,ar,ac⟩,?_⟩
  rintro d ⟨B,br,bd⟩
  obtain rfl : B=A := Z.1.eq_of_same_members B A fun u => (br u).trans (ar u).symm
  exact gh_cj_od_minimum_unique Z bd ac

/-- Reading the actual source's one-coordinate canonical name on
the genuine point-filter returns precisely the bits of the named real. -/
theorem gh_cj_point_digit_name {p R I₀ a F n m c : M.Domain}
    (code : GhCjDigitCode Z p R n m c) (ci : M.mem c I₀) (ar : M.mem a R)
    (point : ∀ i, M.mem i F ↔ M.mem i I₀ ∧ ∃ B, GhCjODMin Z p B i ∧ M.mem a B) :
    M.mem c F ↔ Rd_entry_d n m a := by
  obtain ⟨A,h,ac⟩ := code
  constructor
  · intro cf
    obtain ⟨_,B,bc,ab⟩ := (point c).mp cf
    obtain rfl : B=A := ob_eval_unique_l J Z bc.1 ac.1
    exact ((h a).mp ab).2
  · intro val
    exact (point c).mpr ⟨ci,A,ac,(h a).mpr ⟨ar,val⟩⟩


set_predicate GhCjActualNameTable / ghCjActualNameTable_m (p w R F) in M using Z, Z.1, J :=
  ⟪∀ k, k ∈ F ↔ ∃ n ∈ w, ∃ m ∈ w, ∃ b c,
    kpair0_sat_l(b,n,m) ∧ kpair0_sat_l(k,b,c) ∧ GhCjDigitCode(p,R,n,m,c)⟫

/-- A single genuine object in HOD[p] codes all check-digit edges of the
canonical name: ((n,m),c) is an edge iff c is the least relative-OD
index of the full cylinder y(n)=m. It does not use a list of local
reals, local wellorder of reals, or a generic as a parameter. -/
theorem gh_cj_hod_name_table {p w R I₀ : M.Domain} (real : Baire_d J w R)
    (hi : Hb_d p I₀) (codes : GhCjCodePool Z p R I₀) :
    ∃ F, Hb_d p F ∧ GhCjActualNameTable Z p w R F ∧
      ∀ n m, M.mem n w → M.mem m w → ∃ c, M.mem c I₀ ∧
        GhCjDigitCode Z p R n m c ∧ ∀ b, (J).Codes b n m → Rd_entry_d b c F := by
  obtain ⟨U,uu⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨V,vv⟩ := ZF.exists_cartesianProduct Z J U I₀
  obtainₛ F,fr := ⟪k ∈ V | ∃ n ∈ w, ∃ m ∈ w, ∃ b c, kpair0_sat_l(b,n,m) ∧
    kpair0_sat_l(k,b,c) ∧ GhCjDigitCode(p,R,n,m,c)⟫ using J
  have tab : GhCjActualNameTable Z p w R F := by
    intro k
    refine (fr k).trans ⟨And.right,?_⟩
    rintro ⟨n,nw,m,mw,b,c,bc,kb,cc⟩
    obtain ⟨d,di,_,only⟩ := gh_cj_digit_cylinder Z real codes nw mw
    have ci : M.mem c I₀ := (only c cc).symm ▸ di
    have bu := (uu b).mpr ⟨n,nw,m,mw,bc⟩
    exact ⟨(vv k).mpr ⟨b,bu,c,ci,kb⟩,n,nw,m,mw,b,c,bc,kb,cc⟩
  have ow := real.1.isOrdinal K
  have ordinary : Ob_d p F := by
    let φ : UnarySchema 3 := ⟨closedₛ ghCjActualNameTable_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env M 3 := ⟨fun i => [p,w,R].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p)
      (Fin.cases (ob_ordinal_l Z p ow) (Fin.cases (ob_of_od_l Z p (gh_baire_od Z real)) (fun i => i.elim0))))
    intro Y
    have sat : φ.denote ρ Y ↔ GhCjActualNameTable Z p w R Y := by
      simp only [φ,schema_eval,ghCjActualNameTable_sat_l Z]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members Y F fun k => (h k).trans (tab k).symm,
      fun e => e.symm ▸ tab⟩
  have hf : Hb_d p F := ha_of_members_l Z (oa_bracket_l.mpr ordinary) (by
    intro k kf
    obtain ⟨n,nw,m,mw,b,c,bnm,kbc,cc⟩ := (tab k).mp kf
    obtain ⟨d,di,_,only⟩ := gh_cj_digit_cylinder Z real codes nw mw
    have ci : M.mem c I₀ := (only c cc).symm ▸ di
    exact ha_kpair_l Z (ha_kpair_l Z (ha_ordinal_l Z false p (ow.mem nw))
      (ha_ordinal_l Z false p (ow.mem mw)) bnm) (ha_trans_l hi ci) kbc)
  refine ⟨F,hf,tab,?_⟩
  intro n m nw mw
  obtain ⟨c,ci,cc,_⟩ := gh_cj_digit_cylinder Z real codes nw mw
  refine ⟨c,ci,cc,?_⟩
  intro b bc
  obtain ⟨k,kb⟩ := J.total b c
  exact ⟨k,kb,(tab k).mpr ⟨n,nw,m,mw,b,c,bc,kb,cc⟩⟩

#print axioms gh_cj_hod_name_table

#print axioms gh_cj_digit_cylinder
#print axioms gh_cj_point_digit_name
end UltimateL.Intro.RankMarker



