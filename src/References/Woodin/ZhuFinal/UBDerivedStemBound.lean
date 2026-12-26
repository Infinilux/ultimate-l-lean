import UBDerivedStemBasis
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

set_predicate VpStemBound / vpStemBound_m (S w s a) in M using Z,Z.1,J :=
  ⟪((∀z,z∉s) ∧ a=w) ∨
    ((∃z,z∈s) ∧ ∃ A p,VpStemBasis(s,A) ∧ kpair0_sat_l(p,S,s) ∧ VpSmallOrdinalIndex(p,A,a))⟫

theorem vp_stem_bound_unique {w s a b : M.Domain}
    (x : VpStemBound Z S w s a) (y : VpStemBound Z S w s b) : a=b := by
  rcases x with ⟨empty,eq⟩|⟨⟨z,zs⟩,A,p,basis,pair,index⟩
  · rcases y with ⟨_,eq'⟩|⟨⟨z,zs⟩,_⟩
    · exact Z.1.eq_of_same_members a b fun v=>(eq v).trans (eq' v).symm
    · exact (empty z zs).elim
  · rcases y with ⟨empty,_⟩|⟨_,B,q,basis',pair',index'⟩
    · exact (empty z zs).elim
    · obtain rfl := kpair_unique_l M Z.1 pair pair'
      have eq := Z.1.eq_of_same_members A B fun x=>(basis x).trans (basis' x).symm
      subst B
      exact vp_small_ordinal_index_unique Z p index index'

theorem vp_stem_bound_exists {w R D F s : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ a,M.mem a S→M.IsOrdinal a)
    (space : Fseq_space_d J w D F) (degrees : RelDegreeSpace R S D)
    (sf : M.mem s F) :
    ∃ a,VpStemBound Z S w s a ∧ M.IsOrdinal a ∧
      ∃ E,M.IsSetFunctionFromTo J E w a ∧ M.IsSetSurjectiveOnto J E w a := by
  by_cases non : ∃ z,M.mem z s
  · obtain ⟨A,E,sub,basis,ef,eo⟩ := vp_stem_basis_counted Z S real ad dc ord space degrees sf non
    obtain ⟨p,pair⟩ := J.total S s
    have od := vp_stem_basis_ob Z S pair basis
    obtain ⟨a,l,b,U,h,ha,hl,hb,hu,index,hf,ho,_,_⟩ :=
      vp_small_ordinal_forcing Z p real ad dc sub od ⟨E,ef,eo⟩
    exact ⟨a,.inr ⟨non,A,p,basis,pair,index⟩,ha,h,fn0_function_l K hf,ho⟩
  · obtain ⟨E,inj,onto⟩ := ZF.exists_identityBijection Z J w
    exact ⟨w,.inl ⟨fun z zs=>non ⟨z,zs⟩,fun _=>Iff.rfl⟩,real.1.isOrdinal K,E,inj.1,onto⟩

/-- A single actual Replacement table of canonical countable ordinal
bounds on every stem. No countable choice of degree representatives
or generic filters appears in this construction. -/
theorem vp_stem_bound_table {w R D F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ a,M.mem a S→M.IsOrdinal a)
    (space : Fseq_space_d J w D F) (degrees : RelDegreeSpace R S D) :
    ∃ B I,M.IsSetFunctionFromTo J B F I ∧
      ∀ s a,Rd_entry_d s a B→VpStemBound Z S w s a ∧ M.IsOrdinal a ∧
        ∃ E,M.IsSetFunctionFromTo J E w a∧M.IsSetSurjectiveOnto J E w a := by
  let φ : BinarySchema 2 := ⟨closedₛ vpStemBound_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[S,w].get i,fun _=>S⟩
  have read s a : φ.denote ρ s a ↔ VpStemBound Z S w s a := by
    simp only [φ,schema_eval,vpStemBound_sat_l Z]
    rfl
  obtain ⟨I,cover⟩ := ZF.collection_exists_d Z φ ρ F (fun s sf=>by
    obtain ⟨a,bound,_,_⟩ := vp_stem_bound_exists Z S real ad dc ord space degrees sf
    exact ⟨a,(read s a).mpr bound⟩)
  obtainₛ (point) B,bf,br := ⟪s∈F ↦ a∈I | VpStemBound(S,w,s,a)⟫ using J
  case value =>
    intro s sf
    obtain ⟨a,ai,sa⟩ := cover s sf
    refine ⟨a,ai,(read s a).mp sa,?_⟩
    intro b bound
    exact vp_stem_bound_unique Z S ((read s a).mp sa) bound
  refine ⟨B,I,bf,?_⟩
  intro s a sa
  have old := ((br s a).mp sa).2
  obtain ⟨b,new,ob,enum⟩ := vp_stem_bound_exists Z S real ad dc ord space degrees (bf.input_mem_of_pairMember sa)
  obtain rfl := vp_stem_bound_unique Z S old new
  exact ⟨old,ob,enum⟩

#print axioms vp_stem_bound_unique
#print axioms vp_stem_bound_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
