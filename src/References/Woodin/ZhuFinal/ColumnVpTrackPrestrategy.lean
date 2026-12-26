import ColumnVpTrackImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem repeat_schedule_prefix {w L H y y' u u' k : M.Domain}
    (clock : Turns Z w L H) (yf : M.IsSetFunctionFromTo I y w w) (y'f : M.IsSetFunctionFromTo I y' w w)
    (uf : M.IsSetFunctionFromTo I u w w) (u'f : M.IsSetFunctionFromTo I u' w w)
    (left : Re_d I L u y) (right : Re_d I H u y) (left' : Re_d I L u' y') (right' : Re_d I H u' y')
    (ks : M.MemberSubset k w) (ko : M.IsOrdinal k) (agree : TrackPrefixAgree (M:=M) k y y') :
    TrackPrefixAgree (M:=M) k u u' := by
  intro n nk a b na nb
  have nw := ks n nk
  obtain ⟨i,iw,il|ih⟩ := clock.cover n nw
  · have ik : M.mem i k := (clock.lowL i n il).elim (fun eq=>eq.symm ▸ nk) (ko.transitive n nk i)
    obtain ⟨c,cw,ic⟩ := yf.2.2 i iw
    obtain ⟨d,dw,id⟩ := y'f.2.2 i iw
    have cd := Z.1.eq_of_same_members _ _ (agree i ik c d ic id)
    obtain ⟨n',in',n'c⟩ := (left.2 i c).mp ic
    obtain ⟨n'',in'',n''d⟩ := (left'.2 i d).mp id
    obtain rfl := clock.left.1.1.2 i n n' il in'
    obtain rfl := clock.left.1.1.2 i n n'' il in''
    exact ((uf.1.2 n a c na n'c).trans (cd.trans (u'f.1.2 n d b n''d nb))) ▸ fun _=>Iff.rfl
  · have ik := ko.transitive n nk i (clock.lowH i n ih)
    obtain ⟨c,cw,ic⟩ := yf.2.2 i iw
    obtain ⟨d,dw,id⟩ := y'f.2.2 i iw
    have cd := Z.1.eq_of_same_members _ _ (agree i ik c d ic id)
    obtain ⟨n',in',n'c⟩ := (right.2 i c).mp ic
    obtain ⟨n'',in'',n''d⟩ := (right'.2 i d).mp id
    obtain rfl := clock.right.1.1.2 i n n' ih in'
    obtain rfl := clock.right.1.1.2 i n n'' ih in''
    exact ((uf.1.2 n a c na n'c).trans (cd.trans (u'f.1.2 n d b n''d nb))) ▸ fun _=>Iff.rfl

set_predicate TrackPrestrategyAt / trackPrestrategyAt_m (w B J L H σ T y ν) in M using Z.1,I :=
  ⟪∃u,fn0_sat_l(w,w,u)∧Re_d(L,u,y)∧Re_d(H,u,y)∧fn0_sat_l(T,w,ν)∧
    ∀h m,rd_entry0_sat_l(h,m,ν)↔h∈T∧TrackResponse(w,B,J,σ,u,h,m)⟫

include Z in
theorem track_prestra_at_exists {w Q B J L H σ T y : M.Domain}
    (hw : M.IsOmega w) (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w)
    (yf : M.IsSetFunctionFromTo I y w w) :
    ∃ν,M.IsSetFunctionFromTo I ν T w∧TrackPrestrategyAt Z w B J L H σ T y ν := by
  obtain ⟨u,uf,lr,hr⟩ := clock.join yf yf
  obtain ⟨ν,nf,law⟩ := track_strategy_exists Z hw code space sf uf
  exact ⟨ν,nf,u,fn0_of_function_l K uf,lr,hr,fn0_of_function_l K nf,law⟩

include Z in
theorem track_prestra_at_continuous {w Q B J L H σ T y y' ν ν' h n m m' : M.Domain}
    (hw : M.IsOmega w) (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w)
    (yf : M.IsSetFunctionFromTo I y w w) (y'f : M.IsSetFunctionFromTo I y' w w)
    (nw : M.mem n w) (hf : M.IsSetFunctionFromTo I h n w)
    (agree : TrackPrefixAgree (M:=M) n y y')
    (left : TrackPrestrategyAt Z w B J L H σ T y ν) (right : TrackPrestrategyAt Z w B J L H σ T y' ν')
    (hm : Rd_entry_d h m ν) (hm' : Rd_entry_d h m' ν') : m=m' := by
  obtain ⟨u,uf,lr,hr,nf,law⟩ := left
  obtain ⟨u',u'f,lr',hr',n'f,law'⟩ := right
  have ua := repeat_schedule_prefix Z clock yf y'f (fn0_function_l K uf) (fn0_function_l K u'f) lr hr lr' hr'
    ((hw.isOrdinal K).transitive n nw) ((hw.isOrdinal K).mem nw) agree
  exact track_response_agrees Z hw code space sf (fn0_function_l K uf) (fn0_function_l K u'f) nw hf ua
    ((law h m).mp hm).2 ((law' h m').mp hm').2

include Z in
theorem track_prestra_at_unique {w Q B J L H σ T y ν ν' : M.Domain}
    (hw : M.IsOmega w) (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w)
    (yf : M.IsSetFunctionFromTo I y w w)
    (left : TrackPrestrategyAt Z w B J L H σ T y ν) (right : TrackPrestrategyAt Z w B J L H σ T y ν') : ν=ν' := by
  have l' := left
  have r' := right
  obtain ⟨_,_,_,_,nf,_⟩ := l'
  obtain ⟨_,_,_,_,n'f,_⟩ := r'
  apply nf.ext_l Z.1 n'f
  intro h ht
  obtain ⟨n,nw,hf⟩ := (space h).mp ht
  obtain ⟨m,_,hm⟩ := (fn0_function_l K nf).2.2 h ht
  obtain ⟨m',_,hm'⟩ := (fn0_function_l K n'f).2.2 h ht
  have eq := track_prestra_at_continuous Z hw clock code space sf yf yf nw hf
    (fun i _ a b ia ib=>yf.1.2 i a b ia ib ▸ fun _=>Iff.rfl) left right hm hm'
  exact ⟨m,hm,eq.symm ▸ hm'⟩

include Z in
theorem track_prestra_function_exists {w R Q B J L H σ T : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (sf : M.IsSetFunctionFromTo I σ T w) :
    ∃F V,M.IsFunctionSpace I V T w∧M.IsSetFunctionFromTo I F R V∧
      ∀y ν,Rd_entry_d y ν F↔M.mem y R∧TrackPrestrategyAt Z w B J L H σ T y ν := by
  obtain ⟨V,sv⟩ := ZF.exists_functionSpace Z I T w
  obtainₛ (point) F,ff,fr := ⟪y∈R ↦ ν∈V | TrackPrestrategyAt(w,B,J,L,H,σ,T,y,ν)⟫ using I
  case value =>
    intro y yr
    have yf := (real.2 y).mp yr
    obtain ⟨ν,nf,law⟩ := track_prestra_at_exists Z real.1 clock code space sf yf
    exact ⟨ν,(sv ν).mpr nf,law,fun ν' law'=>track_prestra_at_unique Z real.1 clock code space sf yf law law'⟩
  exact ⟨F,V,sv,ff,fr⟩

#print axioms track_prestra_function_exists
#print axioms track_prestra_at_continuous
end UltimateL.RouteCol
