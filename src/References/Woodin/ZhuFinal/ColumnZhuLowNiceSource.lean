import ColumnZhuBGEvalInclude

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM
set_option maxHeartbeats 2800000

omit CM in
theorem zhu_nice_frame_support {Q a A P V B F τ S : M.Domain}
    (aQ : M.mem a Q) (fr : ZhuNiceVoteFrame Q a A P V B F τ S) :
    Supp_d M Q S := by
  intro t ts q qt
  rcases fr.2.2.2.1 t ts with tB | eq
  · obtain ⟨x,xA,xt⟩ := fr.2.1 t tB
    obtain ⟨y,yx,u,uB,yu,qu⟩ := (fr.1.2 x xA t tB xt).1 q qt
    exact ⟨u,a,qu,fr.2.2.2.2.1 u uB,aQ⟩
  · obtain ⟨p,pP,c,cQ,s,sB,pc,ps,qp⟩ := fr.2.2.1.1 q ((eq q).mp qt)
    exact ⟨s,c,qp,fr.2.2.2.2.1 s sB,cQ⟩

/-- Name construction can take place in an actual native low ZFC
background, not just the large finite-reflecting ground cut. -/
theorem zhu_low_nice_name {D Q a A P V : M.Domain}
    (dt : M.TransitiveSet D) (dn : Nonempty {x // M.mem x D})
    (CD : (rt_model_l D dn).Models ZFC)
    (qD : M.mem Q D) (aD : M.mem a D) (AD : M.mem A D)
    (pD : M.mem P D) (vD : M.mem V D)
    (aq : M.mem a Q) (atrue : M.TransitiveSet A) :
    ∃ B F τ S,M.mem τ D∧M.mem S D∧ZhuNiceVoteFrame Q a A P V B F τ S∧Supp_d M Q S := by
  let N := rt_model_l D dn
  let q : N.Domain := ⟨Q,qD⟩
  let a' : N.Domain := ⟨a,aD⟩
  let aSet : N.Domain := ⟨A,AD⟩
  let p : N.Domain := ⟨P,pD⟩
  let v : N.Domain := ⟨V,vD⟩
  have atr : N.TransitiveSet aSet := fun x hx y hy=>atrue x.val hx y.val hy
  obtain ⟨b,f,t,s,fr⟩ := zhu_nice_vote_frame_exists CD (show N.mem a' q from aq) atr
    (P:=p) (V:=v)
  let ρ : Env N 9 := ⟨fun i=>[q,a',aSet,p,v,b,f,t,s].get i,fun _=>q⟩
  have h := (zhu_nice_vote_frame_read (ZFC.models_zf_l CD).1 ρ (.bound (0:Fin 9)) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mpr fr
  have trf := (rt_model_delta_l dt dn (zhu_nice_vote_frame_delta ..) ρ).mp h
  have fr' : ZhuNiceVoteFrame Q a A P V b.val f.val t.val s.val :=
    (zhu_nice_vote_frame_read Z.1 (image_env_l (fun (x : N.Domain)=>x.val) ρ) (.bound (0:Fin 9)) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mp trf
  exact ⟨b.val,f.val,t.val,s.val,t.property,s.property,fr',zhu_nice_frame_support aq fr'⟩

#print axioms zhu_nice_frame_support
#print axioms zhu_low_nice_name
end UltimateL.RouteCol
