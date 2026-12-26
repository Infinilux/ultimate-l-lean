import UBDerivedLiteralBranchTransport
import ColumnFixedHCSeed
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X M N:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)(ZM:M.Models ZF)(ZN:N.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5000000

include CW ZX ZM ZN in
/-- The actual tagged probe pair in the Mathias model has a
hereditarily countable branch for each symmetric real, and that
branch is literally from the original model. The original pair
is allowed an arbitrarily large ordinal alphabet. -/
theorem vp_probe_union_old_branch (count:∃d:Nat→W.Domain,Function.Surjective d)
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (m:FullMap M N)(k:FullMap N X)(i:FullMap W N)(wk:∀a,k.map (i.map a)=j.map a)
    {ω Rm:M.Domain}(real:Baire_d (kp_pair_l (ZF.modelsKP ZM)) ω Rm)
    (bounded:∀x,X.mem x (k.map (m.map Rm))↔VpNativeBoundedReal Z j w lam f x)
    {B Rw H D X0 G0 A Γ Y F d HT HS Tp Tn:W.Domain}
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    (u:VpProbeUnionData CW w Rw B lam H X0 G0 A Γ Y F d HT HS Tp Tn)
    {x:M.Domain}(xr:M.mem x Rm):
    ∃b,M.mem x Rm∧HCActual (M:=M) ω b∧HCActual (M:=N) (i.map w) (m.map b)∧
      N.IsSetFunctionFromTo J (m.map b) (i.map w) (i.map Y)∧
      (Branch_d (i.map F) (i.map Tp) (m.map b)∨Branch_d (i.map F) (i.map Tn) (m.map b))∧
      N.IsLeftFunctionProjection J (m.map x) (m.map b) (i.map w) (i.map w):=by
  let a:=m.composed k
  have wN:=image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP ZN) hw
  have mw:=image_omega_kp_l m.map m.inj m.full ZM (ZF.modelsKP ZN) real.1
  have we:i.map w=m.map ω:=wN.eq_l ZN.1 mw
  have xR:X.mem (a.map x) (a.map Rm):=a.mem.mpr xr
  have xf:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 x).mp xr)
  have xX:Fn0_d (j.map w) (j.map w) (a.map x):=by
    have eq:j.map w=a.map ω:=(wk w).symm.trans (congrArg k.map we)
    exact eq.symm ▸ image_fn0_weak_l (ZF.modelsKP ZM) ZX.1 a.map a.inj a.full xf
  obtain ⟨s,y,yx,yf⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg xX ((bounded _).mp xR)
  obtain ⟨δ,δl,q,qf,qb,qx,qbound⟩:=vp_fixed_probe_union_hit CW e count hw ol cof tab read u s yf
  obtain ⟨b,bhc,be⟩:=vp_bounded_tag_function_capture CW ZX ZM j e hw ol cof high gen eg r rg a real bounded s δl qf qbound
  let ZS:=ZFC.models_zf_l s.zfc
  let h:=s.i.composed r
  have be':k.map (m.map b)=h.map q:=be
  have yx':h.map y=k.map (m.map x):=yx
  have align c:h.map (s.j.map c)=k.map (i.map c):=by
    change r.map (s.i.map (s.j.map c))=k.map (i.map c)
    rw [s.square,rg _ _ (eg _),wk]
  have ff:Fn0_d (k.map (i.map w)) (k.map (i.map Y)) (k.map (m.map b)):=by
    have hx:=image_fn0_weak_l (ZF.modelsKP ZS) ZX.1 h.map h.inj h.full (fn0_of_function_l (ZF.modelsKP ZS) qf)
    rw [align,align,←be'] at hx
    exact hx
  have ffN:=fn0_function_l (ZF.modelsKP ZN) ((rq_fn_image_l ZN ZX k.map k.inj k.full _ _ _).mpr ff)
  have branch (T:W.Domain)(br:Branch_d (s.j.map F) (s.j.map T) q):Branch_d (i.map F) (i.map T) (m.map b):=by
    apply (vp_literal_branch_image k).mpr
    have hx:=(vp_literal_branch_image h).mp br
    rw [align,align,←be'] at hx
    exact hx
  have left: N.IsLeftFunctionProjection J (m.map x) (m.map b) (i.map w) (i.map w):=by
    apply (vp_literal_left_projection_image ZN ZX k).mpr
    have hx:=(vp_literal_left_projection_image ZS ZX h).mp qx
    rw [align,←be',yx'] at hx
    exact hx
  exact ⟨b,xr,bhc,we.symm ▸ hc_actual_image ZM ZN m bhc,ffN,qb.elim (fun h=>.inl (branch Tp h)) (fun h=>.inr (branch Tn h)),left⟩

#print axioms vp_probe_union_old_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka
