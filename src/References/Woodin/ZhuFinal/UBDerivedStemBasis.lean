import UBDerivedStemOD
import ColumnCountableUnionDC
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate VpStemBasis / vpStemBasis_m (s A) in M :=
  ⟪∀ x,x∈A ↔ ∃ i d,rd_entry0_sat_l(i,d,s)∧x∈d⟫

include Z in
theorem vp_stem_basis_ob {s A p : M.Domain}
    (pair : KPair_d M p S s) (basis : VpStemBasis (M:=M) s A) :
    Ob_d p A := by
  have so := (ordered_pair_ob Z pair).2
  let φ : UnarySchema 1 := ⟨closedₛ vpStemBasis_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>s,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (fun _=>so)
  intro B
  have h : φ.denote ρ B ↔ VpStemBasis (M:=M) s B := by
    simp only [φ,schema_eval,vpStemBasis_sat_l Z.1]
    rfl
  exact h.trans ⟨fun h=>Z.1.eq_of_same_members B A fun x=>(h x).trans (basis x).symm,
    fun eq=>eq.symm ▸ basis⟩

/-- The entire finite stem's real basis, not a selected generator,
is an actual countable OD set. Padding the finite index by a single
already present degree permits an internal DC enumeration. -/
theorem vp_stem_basis_counted {w R D F s : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ a,M.mem a S→M.IsOrdinal a)
    (space : Fseq_space_d J w D F) (degrees : RelDegreeSpace R S D)
    (sf : M.mem s F) (non : ∃ z,M.mem z s) :
    ∃ A E,M.MemberSubset A R ∧ VpStemBasis (M:=M) s A ∧
      M.IsSetFunctionFromTo J E w A∧M.IsSetSurjectiveOnto J E w A := by
  obtain ⟨n,nw,fn⟩ := (space s).mp sf
  obtain ⟨z,zs⟩ := non
  obtain ⟨i,d,pair⟩ := fn.1.1 z zs
  have id : Rd_entry_d i d s := ⟨z,pair,zs⟩
  have dd := fn.output_mem_of_pairMember id
  obtainₛ (point) G,Gf,gr := ⟪j∈w ↦ a∈D |
    rd_entry0_sat_l(j,a,s) ∨ (j∉n ∧ a=d)⟫ using J
  case value =>
    intro j jw
    by_cases jn : M.mem j n
    · obtain ⟨a,aa,ja⟩ := fn.2.2 j jn
      refine ⟨a,aa,.inl ja,?_⟩
      intro a' h
      exact h.elim (fun ja'=>fn.1.2 j a a' ja ja') (fun h=>(h.1 jn).elim)
    · exact ⟨d,dd,.inr ⟨jn,rfl⟩,fun a' h=>h.elim
        (fun ja=>(jn (fn.input_mem_of_pairMember ja)).elim) (fun h=>h.2.symm)⟩
  obtain ⟨A,E,ef,eo,read⟩ := countable_union_dc_enum Z real.1 dc Gf (Q:=R)
    (fun j a ja=>by
      obtain ⟨x,xr,deg⟩ := (degrees a).mp (Gf.output_mem_of_pairMember ja)
      exact ⟨fun b ba=>((deg b).mp ba).1,vp_degree_counted Z S real ad dc ord ⟨x,xr,deg⟩⟩)
  have basis : VpStemBasis (M:=M) s A := by
    intro x
    constructor
    · intro xa
      obtain ⟨j,a,ja,xx⟩ := (read x).mp xa
      rcases ((gr j a).mp ja).2 with hit|⟨_,rfl⟩
      · exact ⟨j,a,hit,xx⟩
      · exact ⟨i,a,id,xx⟩
    · rintro ⟨j,a,ja,xx⟩
      have jw := (real.1.isOrdinal K).transitive n nw j (fn.input_mem_of_pairMember ja)
      exact (read x).mpr ⟨j,a,(gr j a).mpr ⟨jw,.inl ja⟩,xx⟩
  exact ⟨A,E,fun x xa=>by
    obtain ⟨j,d,jd,xd⟩ := (basis x).mp xa
    obtain ⟨r,rr,deg⟩ := (degrees d).mp (fn.output_mem_of_pairMember jd)
    exact ((deg x).mp xd).1,basis,ef,eo⟩

#print axioms vp_stem_basis_ob
#print axioms vp_stem_basis_counted
end UltimateL.HODSeat.RelativeDegree.Vopenka
