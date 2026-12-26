import ColumnVpLocalSteering
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate CanonicalTrackFamily / canonicalTrackFamily_m (w B J L H σ T d F) in M using Z,Z.1,I :=
  ⟪(∀q∈F,∃y ν,kpair0_sat_l(q,y,ν))∧
    ∀y ν,rd_entry0_sat_l(y,ν,F)↔y∈d∧TrackPrestrategyAt(w,B,J,L,H,σ,T,y,ν)⟫

include Z in
theorem canonical_track_family_unique {w B J L H σ T d F F' : M.Domain}
    (one : CanonicalTrackFamily Z w B J L H σ T d F)
    (two : CanonicalTrackFamily Z w B J L H σ T d F') : F=F' := by
  apply Z.1.eq_of_same_members
  intro q
  constructor
  · intro qf
    obtain ⟨y,ν,qy⟩ := one.1 q qf
    obtain ⟨r,ry,rf⟩ := (two.2 y ν).mpr ((one.2 y ν).mp ⟨q,qy,qf⟩)
    exact kpair_unique_l M Z.1 ry qy ▸ rf
  · intro qf
    obtain ⟨y,ν,qy⟩ := two.1 q qf
    obtain ⟨r,ry,rf⟩ := (one.2 y ν).mpr ((two.2 y ν).mp ⟨q,qy,qf⟩)
    exact kpair_unique_l M Z.1 ry qy ▸ rf

include Z in
theorem canonical_track_family_exists {w R Q B J L H σ T d : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w)
    (sub : M.MemberSubset d R) :
    ∃F,CanonicalTrackFamily Z w B J L H σ T d F := by
  obtain ⟨F,V,vs,ff,fr⟩ := track_prestra_function_exists Z (J:=J) real clock code space sf
  obtain ⟨F',rr⟩ := ZF.exists_restriction Z I F d
  exact ⟨F',rr.1,fun y ν=>(rr.2 y ν).trans (and_congr_right fun yd=>(fr y ν).trans
    (and_iff_right (sub y yd)))⟩

include Z in
theorem canonical_track_table {w R S D Q B J L H σ T : M.Domain}
    (real : Baire_d I w R) (ds : RelDegreeSpace R S D)
    (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w) :
    ∃G W,M.IsSetFunctionFromTo I G D W ∧
      ∀d F,Rd_entry_d d F G → CanonicalTrackFamily Z w B J L H σ T d F := by
  obtain ⟨F0,V,vs,ff,fr⟩ := track_prestra_function_exists Z (J:=J) real clock code space sf
  obtainₛ W,wr := ⟪𝒫(F0)⟫
  obtainₛ (point) G,gf,gr := ⟪d∈D ↦ F∈W | CanonicalTrackFamily(w,B,J,L,H,σ,T,d,F)⟫ using I
  case value =>
      intro d hd
      obtain ⟨z,zr,dg⟩ := (ds d).mp hd
      have sub : M.MemberSubset d R := fun x xd=>((dg x).mp xd).1
      obtain ⟨F,rr⟩ := ZF.exists_restriction Z I F0 d
      have fam : CanonicalTrackFamily Z w B J L H σ T d F := ⟨rr.1,fun y ν=>(rr.2 y ν).trans
        (and_congr_right fun yd=>(fr y ν).trans (and_iff_right (sub y yd)))⟩
      have fs : M.MemberSubset F F0 := by
        intro q qf
        obtain ⟨y,ν,qy⟩ := fam.1 q qf
        obtain ⟨r,ry,rf⟩ := ((rr.2 y ν).mp ⟨q,qy,qf⟩).2
        exact kpair_unique_l M Z.1 ry qy ▸ rf
      exact ⟨F,(wr F).mpr fs,fam,fun F' F'fam=>canonical_track_family_unique Z fam F'fam⟩
  exact ⟨G,W,gf,fun d F ent=>((gr d F).mp ent).2⟩

#print axioms canonical_track_table
#print axioms canonical_track_family_exists
end UltimateL.RouteCol
