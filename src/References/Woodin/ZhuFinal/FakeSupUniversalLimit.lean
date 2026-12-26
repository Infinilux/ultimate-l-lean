import FakeSupLexLimit
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate ChildNorm / childNorm_m (G x y v) in M :=
  ⟪∃ p,kpair0_sat_l(p,x,y) ∧ rd_entry0_sat_l(p,v,G)⟫

set_predicate RestrictedTransport / restrictedTransport_m (w R Y Λ y G n x x' f) in M using Z,J :=
  ⟪GhNoDelay(w,R,f) ∧ ∀ t∈R,∀ u∈R,rd_entry0_sat_l(t,u,f) →
    ∀ r∈R,∀ s∈R,GhPlug(w,n,y,t,r) → GhPlug(w,n,y,u,s) →
    ∀ v∈Y,∀ v'∈Y,ChildNorm(G,x',r,v') → ChildNorm(G,x,s,v) → LexPrefixLE(n,Λ,v',v)⟫

set_predicate RestrictedTransportRow / restrictedTransportRow_m (w R Y Λ y G X A i f) in M using Z,J :=
  ⟪∃ j∈w,Formula.satisfies_isSuccessor_iff(j,i) ∧ ∃ x∈X,∃ x'∈X,
    rd_entry0_sat_l(i,x,A) ∧ rd_entry0_sat_l(j,x',A) ∧ RestrictedTransport(w,R,Y,Λ,y,G,i,x,x',f)⟫

/-- Native universal-real limit receiver. The actual tail comparisons
supply a compatible sequence of witnesses converging to the prescribed
universal real, with every child norm eventually constant.
No externally selected sequence is used. -/
theorem universal_limit_transport
    {w R Λ X A Y P G y : M.Domain}
    (real:Baire_d J w R) (dc:Dc_d J w) (yr:M.mem y R)
    (oΛ:M.IsOrdinal Λ) (af:M.IsSetFunctionFromTo J A w X)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (cmp:∀ i j x x',M.SuccessorOf j i→Rd_entry_d i x A→Rd_entry_d j x' A→
      ∃ f,RestrictedTransport Z w R Y Λ y G i x x' f) :
    ∃ H V,M.IsSetFunctionFromTo J H w R ∧ M.IsSetFunctionFromTo J V w Y ∧
      (∀ i r,Rd_entry_d i r H→Initial i y r) ∧
      (∀ i x r v,Rd_entry_d i x A→Rd_entry_d i r H→Rd_entry_d i v V→ChildNorm G x r v) ∧
      ∀ n,M.mem n w→EventualLexPrefix w Λ Y V n := by
  obtain ⟨C,cs⟩ := ZF.exists_functionSpace Z J R R
  obtainₛ U,ur := ⟪w ∪ C⟫
  obtainₛ B,_rel,br := ⟪i, f∈U | f∈C ∧ RestrictedTransportRow(w,R,Y,Λ,y,G,X,A,i,f)⟫ using J
  have total (i:M.Domain) (iw:M.mem i w) : ∃ f,M.mem f C ∧ Rd_entry_d i f B := by
    obtain ⟨j,ij,jw⟩ := real.1.1.2 i iw
    obtain ⟨x,xX,ix⟩ := af.2.2 i iw
    obtain ⟨x',x'X,jx'⟩ := af.2.2 j jw
    obtain ⟨f,law⟩ := cmp i j x x' ij ix jx'
    have fC := (cs f).mpr law.1.1
    exact ⟨f,fC,(br i f).mpr ⟨(ur i).mpr (.inl iw),(ur f).mpr (.inr fC),fC,j,jw,ij,x,xX,x',x'X,ix,jx',law⟩⟩
  obtain ⟨E,ef0,er⟩ := dc_uniformize_l Z real.1 dc total
  have ef := fn0_function_l K ef0
  have read i f (if':Rd_entry_d i f E) : RestrictedTransportRow Z w R Y Λ y G X A i f :=
    ((br i f).mp (er i f if')).2.2.2
  have nd i f (if':Rd_entry_d i f E) : GhNoDelay Z w R f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,law⟩ := read i f if'
    exact law.1
  obtain ⟨L,H,lf,hf,plug,step⟩ := growing_prefix_chart Z real yr cs ef nd
  have totalV i (iw:M.mem i w) : ∃ v,M.mem v Y ∧
      ∃ x,M.mem x X∧∃ r,M.mem r R∧Rd_entry_d i x A ∧ Rd_entry_d i r H ∧ ChildNorm G x r v := by
    obtain ⟨x,xX,ix⟩ := af.2.2 i iw
    obtain ⟨r,rR,ir⟩ := hf.2.2 i iw
    obtain ⟨p,pxr⟩ := J.total x r
    obtain ⟨v,vY,pv⟩ := gf.2.2 p ((prod p).mpr ⟨x,xX,r,rR,pxr⟩)
    exact ⟨v,vY,x,xX,r,rR,ix,ir,p,pxr,pv⟩
  obtainₛ (point) V,vf,vr := ⟪i∈w ↦ v∈Y | ∃ x∈X,∃ r∈R,
    rd_entry0_sat_l(i,x,A) ∧ rd_entry0_sat_l(i,r,H) ∧ ChildNorm(G,x,r,v)⟫ using J
  case unique =>
    rintro i _ v u ⟨x,xX,r,rR,ix,ir,p,pxr,pv⟩ ⟨x',x'X,r',r'R,ix',ir',p',p'xr',p'u⟩
    obtain rfl := af.1.2 i x x' ix ix'
    obtain rfl := hf.1.2 i r r' ir ir'
    have eq := kpair_unique_l M Z.1 p'xr' pxr
    exact gf.1.2 p v u pv (eq ▸ p'u)
  case bound =>
    rintro i v _ ⟨x,xX,r,rR,ix,ir,p,pxr,pv⟩
    exact gf.output_mem_of_pairMember pv
  have vread i x r v (ix:Rd_entry_d i x A) (ir:Rd_entry_d i r H) (iv:Rd_entry_d i v V) :
      ChildNorm G x r v := by
    obtain ⟨_,x',_,r',_,ix',ir',p,pr,pv⟩ := (vr i v).mp iv
    obtain rfl := af.1.2 i x x' ix ix'
    obtain rfl := hf.1.2 i r r' ir ir'
    exact ⟨p,pr,pv⟩
  have falling i j v v' (ij:M.SuccessorOf j i) (iv:Rd_entry_d i v V) (jv':Rd_entry_d j v' V) :
      LexPrefixLE i Λ v' v := by
    have iw := vf.input_mem_of_pairMember iv
    have jw := vf.input_mem_of_pairMember jv'
    obtain ⟨f,fC,if'⟩ := ef.2.2 i iw
    obtain ⟨j',_,ij',x,xX,x',x'X,ix,jx',law⟩ := read i f if'
    obtain rfl := ij.eq Z.1 ij'
    obtain ⟨r,rR,ir⟩ := hf.2.2 i iw
    obtain ⟨s,sR,js⟩ := hf.2.2 j jw
    obtain ⟨u,uR,iu⟩ := lf.2.2 i iw
    obtain ⟨t,tR,jt⟩ := lf.2.2 j jw
    obtain ⟨c,cR,cplug,cu⟩ := step i j f t u r s ij if' iu jt ir js
    exact law.2 c cR u uR cu s sR r rR cplug (plug i u r iu ir)
      v (vf.output_mem_of_pairMember iv) v' (vf.output_mem_of_pairMember jv')
      (vread j x' s v' jx' js jv') (vread i x r v ix ir iv)
  refine ⟨H,V,hf,vf,?_,vread,growing_lex_stabilizes Z real.1 oΛ vf words falling⟩
  intro i r ir
  obtain ⟨t,_,it⟩ := lf.2.2 i (hf.input_mem_of_pairMember ir)
  exact (plug i t r it ir).1

#print axioms universal_limit_transport
end UltimateL.RouteUniform
