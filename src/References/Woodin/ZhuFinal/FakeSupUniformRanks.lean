import FakeSupUniversalReindex
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate RestrictedRankTable / restrictedRankTable_m (w R Y Λ y G X n δ h) in M using Z,J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,X,δ) ∧
    ∀ x∈X,∀ x'∈X,∀ a∈δ,rd_entry0_sat_l(x,a,h)→rd_entry0_sat_l(x',a,h)→
      ∃ f,RestrictedTransport(w,R,Y,Λ,y,G,n,x,x',f)⟫

set_predicate PrefixRankTable / prefixRankTable_m (w R Y Λ G X s δ h) in M using Z,Z.1,J :=
  ⟪∃ n∈w,∃ y∈R,Formula.satisfies_isRestriction_iff(s,y,n) ∧ RestrictedRankTable(w,R,Y,Λ,y,G,X,n,δ,h)⟫

set_predicate PrefixRankBound / prefixRankBound_m (w R Y Λ G X s δ) in M using Z,Z.1,J :=
  ⟪Formula.satisfies_isOrdinal_iff(δ) ∧ ∃ h,PrefixRankTable(w,R,Y,Λ,G,X,s,δ,h)⟫

theorem prefix_rank_bound_exists
    {w R Λ X Y P G s n : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (nw:M.mem n w) (sf:Fn0_d n w s) (oΛ:M.IsOrdinal Λ)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v) :
    ∃ δ,PrefixRankBound Z w R Y Λ G X s δ := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  have sub : M.MemberSubset n w := (real.1.isOrdinal K).transitive.memberSubset nw
  obtain ⟨y,yf,read⟩ := pad_finite_word Z sub sf zw
  have yr := (real.2 y).mpr (fn0_function_l K yf)
  have res : M.IsRestrictionOf J s y n := by
    refine ⟨(fn0_function_l K sf).1.1,fun i a=>⟨?_,?_⟩⟩
    · intro ia
      have in' := (sf.bound_l ia).1
      exact ⟨in',(read i in' a).mpr ia⟩
    · rintro ⟨in',ia⟩
      exact (read i in' a).mp ia
  obtain ⟨δ,h,oδ,hf,test⟩ := restricted_rank_exists Z real ad dc nw yr oΛ prod gf words
  exact ⟨δ,oδ,h,n,nw,y,yr,res,hf,fun x _ x' _ a _ xa x'a=>test x x' a xa x'a⟩

theorem prefix_rank_retarget {w R Λ X Y G s δ γ h:M.Domain}
    (sub:M.MemberSubset δ γ) (fr:PrefixRankTable Z w R Y Λ G X s δ h) :
    PrefixRankTable Z w R Y Λ G X s γ h := by
  obtain ⟨n,nw,y,yr,res,hf,law⟩ := fr
  have hγ := fn0_function_l K ((fn0_of_function_l K hf).retarget_l
    (fun x a xa=>sub a (hf.output_mem_of_pairMember xa)))
  exact ⟨n,nw,y,yr,res,hγ,fun x xX x' x'X a _ xa x'a=>
    law x xX x' x'X a (hf.output_mem_of_pairMember xa) xa x'a⟩

/-- Uniform common ordinal bound and actual rank table over the supplied
countable enumeration of every finite word. Collection is internal;
no choice of a family of sets of reals is used. -/
theorem uniform_prefix_ranks
    {w R Λ X Y P G T E : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (oΛ:M.IsOrdinal Λ)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (fs:Fseq_space_d J w w T) (ef:M.IsSetFunctionFromTo J E w T) :
    ∃ γ B F,M.IsOrdinal γ∧M.IsFunctionSpace J B X γ∧
      M.IsSetFunctionFromTo J F w B ∧
      ∀ i s h,Rd_entry_d i s E→Rd_entry_d i h F→PrefixRankTable Z w R Y Λ G X s γ h := by
  let φ:BinarySchema 6 := ⟨closedₛ[prefixRankBound_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl]
    prefixRankBound_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest⟩
  let ρ:Env M 6 := ⟨fun i=>[w,R,Y,Λ,G,X].get i,fun _=>w⟩
  have read s δ : φ.denote ρ s δ ↔ PrefixRankBound Z w R Y Λ G X s δ := by
    simp only [φ,schema_eval]
    rw [prefixRankBound_sat_l Z]
    rfl
  have total s (st:M.mem s T) : ∃ δ,φ.denote ρ s δ := by
    obtain ⟨n,nw,sf⟩ := (fs s).mp st
    obtain ⟨δ,law⟩ := prefix_rank_bound_exists Z real ad dc nw (fn0_of_function_l K sf) oΛ prod gf words
    exact ⟨δ,(read s δ).mpr law⟩
  obtain ⟨U,uc⟩ := ZF.collection_exists_d Z φ ρ T total
  obtain ⟨γ,oγ,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) U
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J X γ
  obtainₛ W,wr := ⟪w ∪ B⟫
  obtainₛ Q,_rel,qr := ⟪i, h∈W | h∈B ∧ ∃ s∈T,rd_entry0_sat_l(i,s,E) ∧ PrefixRankTable(w,R,Y,Λ,G,X,s,γ,h)⟫ using J
  have tot i (iw:M.mem i w) : ∃ h,M.mem h B ∧ Rd_entry_d i h Q := by
    obtain ⟨s,st,is⟩ := ef.2.2 i iw
    obtain ⟨δ,δU,prop⟩ := uc s st
    obtain ⟨oδ,h,law⟩ := (read s δ).mp prop
    have δγ : M.MemberSubset δ γ := fun a aδ=>bound δ δU a aδ (oδ.mem aδ)
    have law' := prefix_rank_retarget Z δγ law
    obtain ⟨n,nw,y,yr,res,hf,_⟩ := (show PrefixRankTable Z w R Y Λ G X s γ h from law')
    have hB := (bs h).mpr hf
    exact ⟨h,hB,(qr i h).mpr ⟨(wr i).mpr (.inl iw),(wr h).mpr (.inr hB),hB,s,st,is,law'⟩⟩
  obtain ⟨F,ff,fr⟩ := dc_uniformize_l Z real.1 dc tot
  refine ⟨γ,B,F,oγ,bs,fn0_function_l K ff,fun i s h is ih=>?_⟩
  obtain ⟨_,_,_,s',_,is',law⟩ := (qr i h).mp (fr i h ih)
  exact (ef.1.2 i s' s is' is) ▸ law

#print axioms uniform_prefix_ranks
end UltimateL.RouteUniform
