import PresentedCountableFinish
import PresentedCountableDown
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

theorem sum_cofinal_injection {w κ S B E:M.Domain}
    (hw:M.IsOmega w) (_sf:M.IsSetFunctionFromTo J S w κ)
    (cofinal:∀ a,M.mem a κ→∃ i η,M.mem i w∧Rd_entry_d i η S∧M.mem a η)
    (su:NormSum Z w κ S B E) :
    M.CardinalLessOrEqual J κ B := by
  obtainₛ (point) G,gf,gr:=⟪a∈κ ↦ p∈B | ∃ i∈w,∃ η,
    rd_entry0_sat_l(i,η,S)∧a∈η∧kpair0_sat_l(p,a,i)∧
    ∀ j∈i,¬∃ ξ,rd_entry0_sat_l(j,ξ,S)∧a∈ξ⟫ using J
  case value =>
    intro a ak
    obtain ⟨i,η,iw,ie,ae⟩:=cofinal a ak
    obtainₛ D,dr:=⟪j∈w | ∃ ξ,rd_entry0_sat_l(j,ξ,S)∧a∈ξ⟫ using J
    obtain ⟨j,jd,min⟩:=(hw.isOrdinal K).least_eq_l Z.1
      (fun k kd=>((dr k).mp kd).1) ⟨i,(dr i).mpr ⟨iw,η,ie,ae⟩⟩
    obtain ⟨jw,ξ,jx,ax⟩:=(dr j).mp jd
    obtain ⟨p,pcode⟩:=J.total a j
    have least:∀ k,M.mem k j→¬ ∃ ρ,Rd_entry_d k ρ S∧M.mem a ρ:=by
      intro k kj ⟨ρ,kr,ar⟩
      have kw:=(hw.isOrdinal K).transitive j jw k kj
      rcases min k ((dr k).mpr ⟨kw,ρ,kr,ar⟩) with eq|jk
      · exact KP.mem_irrefl_d K j (eq ▸ kj)
      · exact KP.mem_irrefl_d K j (((hw.isOrdinal K).mem jw).transitive k kj j jk)
    refine ⟨p,(su.carrier p).mpr ⟨j,a,ξ,jw,jx,ax,pcode⟩,⟨j,jw,ξ,jx,ax,pcode,least⟩,?_⟩
    intro q
    rintro ⟨k,kw,ρ,kr,ar,qcode,kmin⟩
    rcases (hw.isOrdinal K).compare_eq_l Z.1 jw kw with rfl|jk|kj
    · exact J.unique pcode qcode
    · exact (kmin j jk ⟨ξ,jx,ax⟩).elim
    · exact (least k kj ⟨ρ,kr,ar⟩).elim
  refine ⟨G,gf,?_⟩
  intro a b p ap bp
  obtain ⟨_,i,_,η,_,_,pa,_⟩:=(gr a p).mp ap
  obtain ⟨_,j,_,ξ,_,_,pb,_⟩:=(gr b p).mp bp
  exact (J.injective pa pb).1

/-- Closure at a genuine countable cofinal sequence, with no uniform
choice of ordinal representatives assumed. -/
theorem presented_countable_cofinal {w R θ κ S:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (ord:M.IsOrdinal κ) (ne:∃ a,M.mem a κ)
    (sf:M.IsSetFunctionFromTo J S w κ)
    (cofinal:∀ a,M.mem a κ→∃ i η,M.mem i w∧Rd_entry_d i η S∧M.mem a η)
    (each:∀ i η,Rd_entry_d i η S→GhPresentedNorm Z w R θ η) :
    GhPresentedNorm Z w R θ κ := by
  obtain ⟨h,B,E,H,ho,_,norm,su,hr⟩:=countable_sum_norm Z real ad dc th ord sf each
  obtain ⟨G,inj⟩:=sum_cofinal_injection Z real.1 sf cofinal su
  exact gh_presented_norm_cardinal_bound_zhu Z real ad dc th ho norm
    (ZF.exists_compositionInjection Z J inj hr.bij.1) ne

#print axioms sum_cofinal_injection
#print axioms presented_countable_cofinal
end UltimateL.RouteUniform
