import UBDerivedHomOldSCS
import UBDerivedStageInnerMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 7000000

include CW ZX in
theorem vp_birth_stage_projection_image
    (_hw:W.IsOmega w)(high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (s:Stage){κ Y F:W.Domain}(yp:W.IsCartesianProduct I Y w κ)(_fs:Fseq_space_d I w Y F)
    {T:s.model.Domain}(tree:Tree_d (s.j.map F) T){x:E.Domain}
    (hit:StageProjectionUnion s (s.j.map Y) (s.j.map F) T x):
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZX)) (j.map w) (j.map w) (j.map Y) (j.map F)
      (r.map (s.i.map T)) (r.map x):=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  obtain ⟨t,st,h,hn,y,yf,rfl,br⟩:=hit
  let ZT:=ZFC.models_zf_l t.zfc
  let KT:=ZF.modelsKP ZT
  have pp:= image_product_l (hEN:=ZT.1) (hPN:=KP.exists_pair KT) t.j.map t.j.inj t.j.full yp
  have br':Tp_projection_d (kp_pair_l KT) (t.j.map w) (t.j.map w) (t.j.map Y) (t.j.map F) (h.map T) y:=by
    rw [←hn.1 Y,←hn.1 F];exact br
  let hX:=t.i.composed r
  have bX:=Tp_projection_d.image_l ZT ZX hX.map hX.inj hX.full pp br'
  have align a:hX.map (t.j.map a)=j.map a:=(congrArg r.map (t.square a)).trans (rg _ _ (eg _))
  have te:hX.map (h.map T)=r.map (s.i.map T):=congrArg r.map (maps_on_checked_subsets s t ZE h hn.1 tree.1)
  rw [align,align,align,te] at bX
  exact bX

include CW ZX in
theorem vp_birth_ground_signs
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)(high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {A Rstar:X.Domain}(bounded:∀x,X.mem x Rstar↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage){κ Y F:W.Domain}(yp:W.IsCartesianProduct I Y w κ)(fs:Fseq_space_d I w Y F)
    {T S:s.model.Domain}(tree:Tree_d (s.j.map F) T)(stre:Tree_d (s.j.map F) S)
    (pos:∀x,X.mem x A↔∃ y:E.Domain,r.map y=x∧StageProjectionUnion s (s.j.map Y) (s.j.map F) T y)
    (neg:∀x,X.mem x Rstar→(¬X.mem x A↔∃ y:E.Domain,r.map y=x∧StageProjectionUnion s (s.j.map Y) (s.j.map F) S y)):
    ∃Rb B:s.model.Domain,GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) Rb B (s.j.map κ) (s.j.map Y) (s.j.map F) T S:=by
  let ZS:=ZFC.models_zf_l s.zfc
  let KS:=ZF.modelsKP ZS
  let J:=kp_pair_l KS
  have wS:=image_omega_kp_l s.j.map s.j.inj s.j.full Z KS hw
  have pS:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) s.j.map s.j.inj s.j.full yp
  have fS:=image_fseq_l Z ZS s.j.map s.j.inj s.j.full hw wS fs
  let v:=s.i.composed r
  have wX:=image_omega_kp_l v.map v.inj v.full ZS (ZF.modelsKP ZX) wS
  have align a:v.map (s.j.map a)=j.map a:=(congrArg r.map (s.square a)).trans (rg _ _ (eg _))
  have realS x (xr:Fn0_d (s.j.map w) (s.j.map w) x):X.mem (v.map x) Rstar:=
    (bounded _).mpr (vp_stage_real_is_bounded CW ZX j e hw ol high gen eg r rg s xr)
  have cover x (xr:Fn0_d (s.j.map w) (s.j.map w) x) :
      Tp_projection_d J (s.j.map w) (s.j.map w) (s.j.map Y) (s.j.map F) T x ↔ X.mem (v.map x) A := by
    constructor
    · intro px
      exact (pos _).mpr ⟨s.i.map x,rfl,s,(fun _ h=>h),FullMap.identity _,⟨fun _=>rfl,fun _ _ h=>h⟩,x,xr,rfl,px⟩
    · intro sign
      obtain ⟨y,ye,hit⟩:=(pos _).mp sign
      have hx:=vp_birth_stage_projection_image CW ZX j e hw high gen eg r rg s yp fs tree hit
      rw [ye,←align w,←align Y,←align F] at hx
      exact tp_projection_reflect_l ZS ZX v.map v.inj v.full wS wX (ZFC.dc_l J s.zfc wS) pS fS tree (fn0_function_l KS xr) hx
  have ncover x (xr:Fn0_d (s.j.map w) (s.j.map w) x) :
      Tp_projection_d J (s.j.map w) (s.j.map w) (s.j.map Y) (s.j.map F) S x ↔ ¬X.mem (v.map x) A := by
    constructor
    · intro px
      exact (neg _ (realS x xr)).mpr ⟨s.i.map x,rfl,s,(fun _ h=>h),FullMap.identity _,⟨fun _=>rfl,fun _ _ h=>h⟩,x,xr,rfl,px⟩
    · intro sign
      obtain ⟨y,ye,hit⟩:=(neg _ (realS x xr)).mp sign
      have hx:=vp_birth_stage_projection_image CW ZX j e hw high gen eg r rg s yp fs stre hit
      rw [ye,←align w,←align Y,←align F] at hx
      exact tp_projection_reflect_l ZS ZX v.map v.inj v.full wS wX (ZFC.dc_l J s.zfc wS) pS fS stre (fn0_function_l KS xr) hx
  obtain ⟨Rb,rb⟩:=baire_exists_l J ZS wS
  let ww:=s.j.map w
  let YY:=s.j.map Y
  let FF:=s.j.map F
  obtainₛ B,br:=⟪x∈Rb | Tp_projection_d(ww,ww,YY,FF,T,x)⟫ using J
  refine ⟨Rb,B,rb,pS,fS,tree,stre,?_⟩
  intro x xr
  have xR:s.model.mem x Rb:=(rb.2 x).mpr (fn0_function_l KS xr)
  have read:s.model.mem x B↔Tp_projection_d J ww ww YY FF T x:=(br x).trans (and_iff_right xR)
  exact ⟨read.symm,(ncover x xr).trans ((not_congr (read.trans (cover x xr))).symm)⟩

#print axioms vp_birth_stage_projection_image
#print axioms vp_birth_ground_signs
end UltimateL.HODSeat.RelativeDegree.Vopenka
