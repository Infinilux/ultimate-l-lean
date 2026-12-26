import ColumnZhuActualLargestSuslin
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

def ZhuSuslinPC (w R κ:M.Domain) (h:M.Domain→Prop):Prop:=
  ∃ A,M.MemberSubset A R∧GhOrdinaryProjection Z w κ A∧
    ∀x,Fn0_d w w x→(M.mem x A↔h x)

def ZhuPosBinaryTest (w R κ:M.Domain) (h:M.Domain→M.Domain→Prop):Prop:=
  ∀ {a b:M.Domain→M.Domain},GhRealName (M:=M) w a→GhRealName (M:=M) w b→
    ZhuSuslinPC Z w R κ (fun x=>h (a x) (b x))

variable {w R θ κ A:M.Domain}
variable (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
variable (card:M.IsInfiniteCardinal J w κ)
variable (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B)
variable {h k:M.Domain→Prop} {l r:M.Domain→M.Domain}

include Z in
theorem zpc_congr (p:ZhuSuslinPC Z w R κ h) (eq:∀x,Fn0_d w w x→(h x↔k x)):
    ZhuSuslinPC Z w R κ k:=by
  obtain ⟨A,ar,pos,read⟩:=p
  exact ⟨A,ar,pos,fun x xf=>(read x xf).trans (eq x xf)⟩

include real ad dc th cover in
theorem zpc_from_pc (p:GhPointclass Z w R θ h):ZhuSuslinPC Z w R κ h:=by
  obtain ⟨A,pres,read⟩:=p
  have ar:M.MemberSubset A R:=by
    obtain ⟨_,_,_,_,_,_,d⟩:=pres
    exact fun x xa=>((d x).mp xa).1
  obtain ⟨a,Q,_,H,T,_,_,aθ,_,prod,space,tree,_,_,_,proj⟩:=gh_denormalize Z real ad dc th pres
  exact ⟨A,ar,cover A ar ⟨a,th.1.mem aθ,Q,H,T,prod,space,tree,proj⟩,read⟩

include real card in
theorem zpc_project {B:M.Domain} {P:M.Domain→M.Domain→Prop}
    (read:∀x y,Fn0_d w w x→Fn0_d w w y→(GhClosedPair (M:=M) w B x y↔P x y))
    (yes:ZhuSuslinPC Z w R κ h):
    ZhuSuslinPC Z w R κ (fun x=>∃y,Fn0_d w w y∧P x y∧h y):=by
  obtain ⟨E,_,ep,law⟩:=yes
  obtain ⟨Q,H,T,pair,space,tree,hit⟩:=ep
  obtainₛ A,a:=⟪x∈R |∃y,Fn0_d(w,w,y)∧GhClosedPair(w,B,x,y)∧y∈E⟫ using J
  have spec x (xf:Fn0_d w w x):M.mem x A↔∃y,Fn0_d w w y∧GhClosedPair (M:=M) w B x y∧M.mem y E:=
    (a x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))
  obtain ⟨e,inj⟩:=ZF.infinite_product_l J Z real.1 card card.2
    ⟨_,(ZF.exists_identityBijection Z J κ).choose_spec.1⟩ pair
  obtainₛ D,prod:=⟪w × κ⟫ using J
  obtain ⟨G,words⟩:=ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨U,ut,join⟩:=ordinary_join_tree Z (w:=w) (P:=κ) (Q:=Q) (T:=T) (C:=B) (B:=κ) (e:=e) (D:=D) (G:=G)
  refine ⟨A,fun x xa=>((a x).mp xa).1,⟨D,G,U,prod,words,ut,?_⟩,?_⟩
  · intro x xf
    refine ⟨?_,?_⟩
    · intro pos
      obtain ⟨y,yf,xy,yp⟩:=gh_join_projects Z real.1 pair space inj prod words join xf pos
      exact (spec x xf).mpr ⟨y,yf,xy,(hit y yf).mp yp⟩
    · intro xa
      obtain ⟨y,yf,xy,ye⟩:=(spec x xf).mp xa
      exact ordinary_join_reverse Z real.1 pair space tree inj prod words join xf yf xy ((hit y yf).mpr ye)
  · intro x xf
    exact (spec x xf).trans (exists_congr fun y=>and_congr_right fun yf=>and_congr (read x y xf yf) (law y yf))

include real card in
theorem zpc_closed_ex {H:M.Domain} {P:M.Domain→M.Domain→Prop}
    (read:∀x y,Fn0_d w w x→Fn0_d w w y→(Rd_entry_d x y H↔P x y))
    (cl:GhPairClosed (M:=M) w P) (yes:ZhuSuslinPC Z w R κ h):
    ZhuSuslinPC Z w R κ (fun x=>∃y,Fn0_d w w y∧P x y∧h y):=by
  obtain ⟨_,b⟩:=gh_plain_closed Z real read cl
  exact zpc_project Z real card b yes

include real card in
theorem zpc_ex {body:M.Domain→M.Domain→Prop} (coord:GhCoordinates (M:=M) w l r)
    (yes:ZhuSuslinPC Z w R κ (fun x=>body (l x) (r x))):
    ZhuSuslinPC Z w R κ (fun x=>∃y,M.mem y R∧body x y):=by
  obtain ⟨I,idx⟩:=ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨B,_,read⟩:=gh_inverse_guard Z real idx coord.1
  apply zpc_congr Z (zpc_project Z real card read yes)
  intro x xf
  constructor
  · rintro ⟨u,uf,rfl,ok⟩
    exact ⟨r u,(real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 u uf)),ok⟩
  · rintro ⟨y,yr,h⟩
    obtain ⟨u,uf,p,q⟩:=coord.2.2 x y xf (fn0_of_function_l K ((real.2 y).mp yr))
    exact ⟨u,uf,p.symm,by rw [p,q]; exact h⟩

include real card in
theorem zpc_subst {a:M.Domain→M.Domain} (na:GhRealName (M:=M) w a)
    (yes:ZhuSuslinPC Z w R κ h):ZhuSuslinPC Z w R κ (fun x=>h (a x)):=by
  obtain ⟨G,_,read⟩:=na.1
  have op:=zpc_closed_ex Z real card (fun x y xf _=>read x xf y)
    (gh_graph_closed Z real.1 na.2.1) yes
  exact zpc_congr Z op fun x xf=>⟨fun ⟨_,_,eq,h⟩=>eq▸h,fun h=>⟨_,na.2.2 x xf,rfl,h⟩⟩

include real ad dc th cover card in
theorem zpc_all {body:M.Domain→M.Domain→Prop} (_coord:GhCoordinates (M:=M) w l r)
    (spl:∀x,Fn0_d w w x→GhSplit Z w x (l x) (r x))
    (yes:ZhuSuslinPC Z w R κ (fun x=>body (l x) (r x))):
    ZhuSuslinPC Z w R κ (fun x=>∀y,M.mem y R→body x y):=by
  obtain ⟨A,ar,ap,read⟩:=yes
  -- The ordinal bound is recovered by largest-Suslin cover, not by
  -- assuming a scale or homogeneous norm of the positive set.
  obtain ⟨X,γ,gt,pos,law⟩:=vp_suslin_universal_real Z real ad dc th ar card.1.1 ap
  have sub:M.MemberSubset X R:=fun x xx=>((law x).mp xx).1
  refine ⟨X,sub,cover X sub ⟨γ,th.1.mem gt,pos⟩,?_⟩
  intro x xf
  have xr: M.mem x R:=(real.2 x).mpr (fn0_function_l K xf)
  refine (law x).trans ⟨?_,?_⟩
  · intro h y yr
    obtain ⟨t,ta,sp⟩:=h.2 y yr
    have tf:=fn0_of_function_l K ((real.2 t).mp (ar t ta))
    obtain ⟨eq1,eq2⟩:=gh_split_eq Z real.1 (spl t tf) sp
    have h':body (l t) (r t):=(read t tf).mp ta
    exact eq1 ▸ eq2 ▸ h'

  · intro h
    refine ⟨xr,fun y yr=>?_⟩
    obtain ⟨t,tr,sp⟩:=gh_split_pair Z real xr yr
    have tf:=fn0_of_function_l K ((real.2 t).mp tr)
    obtain ⟨eq1,eq2⟩:=gh_split_eq Z real.1 (spl t tf) sp
    have p:body (l t) (r t):=eq1.symm ▸ eq2.symm ▸ h y yr
    exact ⟨t,(read t tf).mpr p,sp⟩

#print axioms zpc_congr
#print axioms zpc_from_pc
#print axioms zpc_project
#print axioms zpc_closed_ex
#print axioms zpc_ex
#print axioms zpc_subst
#print axioms zpc_all
end UltimateL.RouteCol
