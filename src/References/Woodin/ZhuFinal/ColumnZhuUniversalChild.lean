import FakeSupUniversalScale
import UltimateL_WoodinLeftmostScaleNorms
import UltimateL_WoodinGHRealSplit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.RouteUniform UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4400000

theorem vp_pair_initial {w n u u' y y' z z' : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (p : GhSplit Z w u y z) (p' : GhSplit Z w u' y' z')
    (ly : Initial (M:=M) n y y') (lz : Initial (M:=M) n z z') : Initial (M:=M) n u u' := by
  obtain ⟨L,H,c⟩ := gh_clock_exists Z hw
  have cd : GhDigits Z w L H := ⟨c.turns.left.1,c.turns.right.1,c.left_read,c.right_read⟩
  obtain ⟨l,h,g,pl,ph⟩ := p
  obtain ⟨l',h',g',pl',ph'⟩ := p'
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z hw cd g
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z hw cd g'
  have atIndex {D a b i j v} (fn : M.IsSetFunctionFromTo I D w w) (split : Re_d I D a b) (ij : Rd_entry_d i j D) :
      Rd_entry_d j v a ↔ Rd_entry_d i v b := by
    constructor
    · exact fun jv => (split.2 _ _).mpr ⟨j,ij,jv⟩
    · intro iv
      obtain ⟨k,ik,kv⟩ := (split.2 i v).mp iv
      exact fn.1.2 _ _ _ ik ij ▸ kv
  intro j jn v jv
  obtain ⟨i,_,ij|ij⟩ := c.turns.cover j ((hw.isOrdinal K).transitive n nw j jn)
  · have low := c.turns.lowL i j ij
    have inn := low.elim (fun eq => eq.symm ▸ jn) ((hw.members_areOrdinals K n nw).transitive j jn i)
    exact (atIndex c.turns.left.1 pl' ij).mpr (ly i inn v ((atIndex c.turns.left.1 pl ij).mp jv))
  · have inn := (hw.members_areOrdinals K n nw).transitive j jn i (c.turns.lowH i j ij)
    exact (atIndex c.turns.right.1 ph' ij).mpr (lz i inn v ((atIndex c.turns.right.1 ph ij).mp jv))


include Z in
theorem vp_pair_code_unique {w R r s x y:M.Domain}
    (real:Baire_d I w R) (rr:M.mem r R) (sr:M.mem s R)
    (rp:GhSplit Z w r x y) (sp:GhSplit Z w s x y):r=s := by
  apply (fn0_of_function_l K ((real.2 r).mp rr)).ext_l Z.1 (fn0_of_function_l K ((real.2 s).mp sr))
  intro i iw
  obtain ⟨n,suc,nw⟩:=real.1.1.2 i iw
  obtain ⟨a,_,ia⟩:=((real.2 r).mp rr).2.2 i iw
  exact ⟨a,ia,vp_pair_initial Z real.1 nw rp sp (fun _ _ _ h=>h) (fun _ _ _ h=>h) i suc.predecessor_mem a ia⟩

set_predicate VpZhuPositivePair / vpZhuPositivePair_m (w A x y) in M using Z,I :=
  ⟪∃p∈A,GhSplit(w,p,x,y)⟫

include Z in
theorem vp_suslin_child_graph {w R κ A Q F T X:M.Domain}
    (real:Baire_d I w R) (ar:M.MemberSubset A R)
    (oκ:M.IsOrdinal κ) (qp:M.IsCartesianProduct I Q w κ)
    (fs:Fseq_space_d I w Q F)
    (read:∀x,Fn0_d w w x→(Tp_projection_d I w w Q F T x↔M.mem x A))
    (xr:M.MemberSubset X R)
    (domain:∀ x,M.mem x R→(M.mem x X↔∀ y,M.mem y R→VpZhuPositivePair Z w A x y)):
    ∃ Y P G,M.IsCartesianProduct I P X R∧M.IsSetFunctionFromTo I G P Y∧
      (∀v,M.mem v Y→Fn0_d w κ v)∧
      UniversalChildLimit Z w R X Y κ G (VpZhuPositivePair Z w A) := by
  obtain ⟨U,H,Y,space,hf,ur,lim⟩:=leftmost_norm_vector_function Z real.1 oκ qp fs
  have e:U=A:=Z.1.eq_of_same_members U A (fun x=>by
    constructor
    · intro xu
      obtain ⟨b,bf,bt,lp⟩:=(ur x).mp xu
      exact (read x (fn0_of_function_l K lp.1)).mp ⟨b,bf,bt,lp⟩
    · intro xa
      exact (ur x).mpr ((read x (fn0_of_function_l K ((real.2 x).mp (ar x xa)))).mpr xa))
  subst U
  obtainₛ P,prod:=⟪X×R⟫ using I
  obtainₛ (point) G,gf,gr:=⟪p∈P ↦ v∈Y | ∃x∈X,∃y∈R,kpair0_sat_l(p,x,y)∧
    ∃r∈A,GhSplit(w,r,x,y)∧rd_entry0_sat_l(r,v,H)⟫ using I
  case value =>
    intro p pp
    obtain ⟨x,xx,y,yr,pair⟩:=(prod p).mp pp
    obtain ⟨r,ra,rp⟩:=(domain x (xr x xx)).mp xx y yr
    obtain ⟨v,vy,rv⟩:=hf.2.2 r ra
    refine ⟨v,vy,⟨x,xx,y,yr,pair,r,ra,rp,rv⟩,?_⟩
    rintro v' ⟨x',_,y',_,pair',s,sa,sp,sv⟩
    obtain ⟨rfl,rfl⟩:=I.injective pair pair'
    obtain rfl:=vp_pair_code_unique Z real (ar r ra) (ar s sa) rp sp
    exact hf.1.2 _ _ _ rv sv
  refine ⟨Y,P,G,prod,gf,fun v vy=>fn0_of_function_l K ((space v).mp vy),?_⟩
  intro x y B D V xR yR bf df vf nearX nearY rows event
  obtain ⟨r,rr,rp⟩:=gh_split_pair Z real xR yR
  obtainₛ (point) C,cf,cr:=⟪i∈w ↦ t∈A | t∈A∧∃u∈X,∃s∈R,
    rd_entry0_sat_l(i,u,B)∧rd_entry0_sat_l(i,s,D)∧GhSplit(w,t,u,s)⟫ using I
  case total =>
    intro i iw
    obtain ⟨u,ux,iu⟩:=bf.2.2 i iw
    obtain ⟨s,sr,is⟩:=df.2.2 i iw
    obtain ⟨t,ta,tp⟩:=(domain u (xr u ux)).mp ux s sr
    exact ⟨t,ta,u,ux,s,sr,iu,is,tp⟩
  case unique =>
    rintro i iw t t' ⟨ta,u,_,s,_,iu,is,tp⟩ ⟨ta',u',_,s',_,iu',is',tp'⟩
    obtain rfl:=bf.1.2 _ _ _ iu iu'
    obtain rfl:=df.1.2 _ _ _ is is'
    exact vp_pair_code_unique Z real (ar t ta) (ar t' ta') tp tp' 
  have cRead i t v (it:Rd_entry_d i t C) (iv:Rd_entry_d i v V):Rd_entry_d t v H := by
    obtain ⟨iw,ta,u,ux,s,sr,iu,is,tp⟩:=(cr i t).mp it
    obtain ⟨p,pu,pv⟩:=rows i u s v iu is iv
    obtain ⟨_,u',_,s',_,p',t',ta,tp',tv⟩:=(gr p v).mp pv
    obtain ⟨rfl,rfl⟩:=I.injective pu p'
    obtain rfl:=vp_pair_code_unique Z real (ar t (cf.output_mem_of_pairMember it)) (ar t' ta) tp tp'
    exact tv
  have tNear i t (it:Rd_entry_d i t C):Initial (M:=M) i r t:=by
    obtain ⟨iw,ta,u,ux,s,sr,iu,is,tp⟩:=(cr i t).mp it
    exact vp_pair_initial Z real.1 iw rp tp (nearX i u iu) (nearY i s is)
  have ra:M.mem r A:=by
    apply lim r C (fn0_of_function_l K ((real.2 r).mp rr)) (fn0_of_function_l K cf)
    intro i iw
    obtain ⟨n,suc,nw⟩:=real.1.1.2 i iw
    obtain ⟨m,mw,stable⟩:=event n nw
    obtain ⟨l,lw,ml,nl⟩:∃l,M.mem l w∧M.MemberSubset m l∧M.MemberSubset n l:=by
      rcases KP.ordinal_trichotomy_l K (real.1.members_areOrdinals K m mw) (real.1.members_areOrdinals K n nw) with eq|lt|gt
      · exact ⟨m,mw,fun _ h=>h,eq.symm ▸ fun _ h=>h⟩
      · exact ⟨n,nw,(real.1.members_areOrdinals K n nw).transitive.memberSubset lt,fun _ h=>h⟩
      · exact ⟨m,mw,fun _ h=>h,(real.1.members_areOrdinals K m mw).transitive.memberSubset gt⟩
    obtain ⟨v,vy,lv⟩:=vf.2.2 l lw
    obtain ⟨b,bk,ib⟩:=(fn0_of_function_l K ((space v).mp vy)).2.1 i iw
    obtain ⟨a,_,ia⟩:=((real.2 r).mp rr).2.2 i iw
    refine ⟨a,b,l,ia,bk,lw,?_⟩
    intro j jw lj t jt
    obtain ⟨q,qy,jq⟩:=vf.2.2 j jw
    have lm:¬M.mem l m:=fun h=>KP.mem_irrefl_d K l (ml l h)
    have jm:¬M.mem j m:=fun h=>KP.mem_irrefl_d K j (lj j (ml j h))
    exact ⟨q,cRead j t q jt jq,tNear j t jt i (lj i (nl i suc.predecessor_mem)) a ia,
      stable l lw lm j jw jm v vy q qy lv jq i suc.predecessor_mem b bk ib⟩
  exact ⟨r,ra,rp⟩

#print axioms vp_pair_initial
#print axioms vp_pair_code_unique
#print axioms vp_suslin_child_graph
end UltimateL.RouteCol
