import ColumnVpTrackPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate TrackResponse / trackResponse_m (w B J σ u h m) in M :=
  ⟪∃n∈w,fn0_sat_l(n,w,h)∧∃x r t p z,
    fn0_sat_l(w,w,x)∧h⊆x∧fn0_sat_l(w,w,r)∧TwoTrackLift(w,B,J,σ,x,u,r)∧
    fn0_sat_l(n,w,t)∧t⊆r∧rd_entry0_sat_l(t,p,σ)∧TrackDigit(B,m,z,p)⟫

include Z in
theorem track_response_exists {w Q B J σ u T h : M.Domain}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sig : M.IsSetFunctionFromTo I σ T w)
    (uf : M.IsSetFunctionFromTo I u w w) (ht : M.mem h T) :
    ∃m,M.mem m w∧TrackResponse (M:=M) w B J σ u h m := by
  obtain ⟨n,nw,hf⟩ := (space h).mp ht
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨x,xf,hx,_⟩ := ds_extend_l I Z hw nw hf ow
  obtain ⟨r,rf,lift⟩ := two_track_lift_exists Z hw code space sig xf uf
  obtain ⟨t,tf,tr,_⟩ := ds_prefix_l I Z hw rf nw
  obtain ⟨p,pw,tp⟩ := sig.2.2 t ((space t).mpr ⟨n,nw,tf⟩)
  obtain ⟨m,z,mw,zw,hit⟩ := track_digit_decode Z code pw
  exact ⟨m,mw,n,nw,fn0_of_function_l K hf,x,r,t,p,z,fn0_of_function_l K xf,
    (ds_restrict_iff_l I hf xf.1).mp hx,fn0_of_function_l K rf,lift,fn0_of_function_l K tf,
    (ds_restrict_iff_l I tf rf.1).mp tr,tp,hit⟩

include Z in
theorem track_response_agrees {w Q B J σ u u' T h m m' n : M.Domain}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sig : M.IsSetFunctionFromTo I σ T w)
    (uf : M.IsSetFunctionFromTo I u w w) (u'f : M.IsSetFunctionFromTo I u' w w)
    (nw : M.mem n w) (hf : M.IsSetFunctionFromTo I h n w)
    (ua : TrackPrefixAgree (M:=M) n u u')
    (one : TrackResponse (M:=M) w B J σ u h m) (two : TrackResponse (M:=M) w B J σ u' h m') :
    m=m' := by
  obtain ⟨n₁,n₁w,h₁,x,r,t,p,z,xf,hx,rf,lift,tf,tr,tp,hit⟩ := one
  obtain ⟨n₂,n₂w,h₂,x',r',t',p',z',x'f,hx',r'f,lift',t'f,tr',tp',hit'⟩ := two
  obtain rfl := hf.2.1.eq Z.1 (fn0_function_l K h₁).2.1
  obtain rfl := hf.2.1.eq Z.1 (fn0_function_l K h₂).2.1
  have xa : TrackPrefixAgree (M:=M) n x x' := by
    intro i ni a b ia ib
    obtain ⟨v,_,iv⟩ := hf.2.2 i ni
    obtain ⟨q,pair,iv'⟩ := iv
    have v1 : Rd_entry_d i v x := ⟨q,pair,hx q iv'⟩
    have v2 : Rd_entry_d i v x' := ⟨q,pair,hx' q iv'⟩
    exact ((fn0_function_l K xf).1.2 i a v ia v1).trans ((fn0_function_l K x'f).1.2 i v b v2 ib) ▸ fun _=>Iff.rfl
  have ra := track_lift_prefix Z hw code space sig (fn0_function_l K xf) (fn0_function_l K x'f) uf u'f
    (fn0_function_l K rf) (fn0_function_l K r'f) ((hw.isOrdinal K).transitive n nw) ((hw.isOrdinal K).mem nw)
    xa ua lift lift'
  have eqt : t=t' := by
    apply tf.ext_l Z.1 t'f
    intro i ni
    obtain ⟨a,_,ia⟩ := (fn0_function_l K tf).2.2 i ni
    obtain ⟨b,_,ib⟩ := (fn0_function_l K t'f).2.2 i ni
    obtain ⟨q,qp,qt⟩ := ia
    obtain ⟨s,sp,st⟩ := ib
    have va : Rd_entry_d i a r := ⟨q,qp,tr q qt⟩
    have vb : Rd_entry_d i b r' := ⟨s,sp,tr' s st⟩
    have eq := Z.1.eq_of_same_members _ _ (ra i ni a b va vb)
    exact ⟨a,⟨q,qp,qt⟩,eq.symm ▸ ⟨s,sp,st⟩⟩
  subst t'
  obtain rfl := sig.1.2 t p p' tp tp'
  exact (track_digit_injective Z code hit hit').1

include Z in
theorem track_strategy_exists {w Q B J σ u T : M.Domain}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sig : M.IsSetFunctionFromTo I σ T w)
    (uf : M.IsSetFunctionFromTo I u w w) :
    ∃ν,M.IsSetFunctionFromTo I ν T w ∧ ∀h m,Rd_entry_d h m ν↔M.mem h T∧TrackResponse (M:=M) w B J σ u h m := by
  obtainₛ (point) ν,nf,nr := ⟪h∈T ↦ m∈w | TrackResponse(w,B,J,σ,u,h,m)⟫ using I
  case value =>
    intro h ht
    obtain ⟨m,mw,hit⟩ := track_response_exists Z hw code space sig uf ht
    obtain ⟨n,nw,hf⟩ := (space h).mp ht
    refine ⟨m,mw,hit,?_⟩
    intro m' hit'
    exact track_response_agrees Z hw code space sig uf uf nw hf
      (fun i _ a b ia ib=>uf.1.2 i a b ia ib ▸ fun _=>Iff.rfl) hit hit'
  exact ⟨ν,nf,nr⟩

#print axioms track_strategy_exists
end UltimateL.RouteCol
