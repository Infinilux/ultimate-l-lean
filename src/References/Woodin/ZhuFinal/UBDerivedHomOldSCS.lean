import UBDerivedHomOldSigns
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Sealing.Measure
variable {M W X:Structure.{0}} (ZM:M.Models ZF)(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 7000000

include CW in
theorem vp_native_move_real_after (ZE:E.Models ZF)(hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (s t:Stage){y:t.model.Domain}(fy:Fn0_d (t.j.map w) (t.j.map w) y):
    ∃ v:Stage,W.MemberSubset s.α v.α∧∃ h:FullMap s.model v.model,SameStageNames s v h∧
      ∃ z,Fn0_d (v.j.map w) (v.j.map w) z∧v.i.map z=t.i.map y:=by
  by_cases le:W.MemberSubset s.α t.α
  · obtain ⟨h,hn⟩:=same_names_between s t ol hw le
    exact ⟨t,le,h,hn,y,fy,rfl⟩
  · have rev:W.MemberSubset t.α s.α:=by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ol.mem s.lt) (ol.mem t.lt) with eq|lt|gt
      · exact (le (fun a ha=>eq ▸ ha)).elim
      · exact (le ((ol.mem t.lt).transitive.memberSubset lt)).elim
      · exact (ol.mem s.lt).transitive.memberSubset gt
    obtain ⟨h,hn⟩:=same_names_between t s ol hw rev
    let ZS:=ZFC.models_zf_l s.zfc
    let ZT:=ZFC.models_zf_l t.zfc
    obtain ⟨B,prod⟩:=ZF.exists_cartesianProduct Z I w w
    have box:=image_product_l (hEN:=ZT.1) (hPN:=KP.exists_pair (ZF.modelsKP ZT)) t.j.map t.j.inj t.j.full prod
    have sub:t.model.MemberSubset y (t.j.map B):=fun a ha=>(box a).mpr (fy.1 a ha)
    have gf:Fn0_d (s.j.map w) (s.j.map w) (h.map y):=hn.1 w ▸ image_fn0_weak_l (ZF.modelsKP ZT) ZS.1 h.map h.inj h.full fy
    exact ⟨s,fun _ h=>h,FullMap.identity _,⟨fun _=>rfl,fun _ _ h=>h⟩,h.map y,gf,maps_on_checked_subsets t s ZE h hn.1 sub⟩

/-- Native Hom* on the symmetric real carrier, not on every real of a
    possibly singular full-collapse extension. The same birth-stage
    pair is absolutely complemented for all small posets and both
    signs are literal unions of later stage projections. -/
def VpSymmetricHomWitness (A Rstar:X.Domain) (r:FullMap E X):Prop:=
  ∃s:Stage,∃ κ Y F:W.Domain,
    W.IsOrdinal κ∧W.IsCartesianProduct I Y w κ∧Fseq_space_d I w Y F∧
    ∃ T S:s.model.Domain,Tree_d (s.j.map F) T∧Tree_d (s.j.map F) S∧
    (∀Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) (s.j.map Y) (s.j.map F) T S)∧
    (∀x,X.mem x A↔∃ y: E.Domain,r.map y=x∧StageProjectionUnion s (s.j.map Y) (s.j.map F) T y)∧
    (∀x,X.mem x Rstar→(¬X.mem x A↔∃ y:E.Domain,r.map y=x∧StageProjectionUnion s (s.j.map Y) (s.j.map F) S y))

include ZM CW ZX in
/-- Old SCS pointsets of the original same-real model are actually
    members of the inverse construction's Hom* pointclass. This does
    not identify high non-SCS generators with Hom*. -/
theorem vp_native_old_scs_homstar (a:FullMap M X)
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (ords:∀α,X.IsOrdinal α→∃β,W.IsOrdinal β∧j.map β=α)
    (carry:∀ C β,M.IsOrdinal β→M.MemberSubset C β→VpNativeBoundedValue Z j w lam f (a.map C))
    {ω Rm A Ω Y F T S:M.Domain}(real:Baire_d J ω Rm)(dc:Dc_d J ω)
    (sub:M.MemberSubset A Rm)(oΩ:M.IsOrdinal Ω)
    (pair:GroundPair ZM ω Rm A Ω Y F T S)
    (bounded:∀x,X.mem x (a.map Rm)↔VpNativeBoundedReal Z j w lam f x):
    VpSymmetricHomWitness CW (w:=w) (lam:=lam) j e (a.map A) (a.map Rm) r:=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  obtain ⟨s,κ,Y₀,F₀,oκ,p₀,f₀,T₀,S₀,tp,sp,we,ke,ye,fe,te,se⟩:=
    vp_native_old_pair_birth ZM CW ZX j e a hw ol high gen eg r rg ords carry real.1 oΩ pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1
  let ZS:=ZFC.models_zf_l s.zfc
  have wS:=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  have pS:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full p₀
  have fS:=image_fseq_l Z ZS s.j.map s.j.inj s.j.full hw wS f₀
  have signs (t:Stage) (h:FullMap s.model t.model) (st:W.MemberSubset s.α t.α) (hn:SameStageNames s t h) (y:t.model.Domain) (fy:Fn0_d (t.j.map w) (t.j.map w) y):=vp_native_old_pair_stage_signs ZM CW ZX j e a hw ol high gen eg r rg real dc pair bounded s
    p₀ f₀ tp sp we ye fe te se t st h hn (y:=y) fy
  -- Each real of a later bounded stage is one of the actual original reals, so no new counterexample
  -- to complementarity can be forced by any small poset at birth.
  have comp:=vp_native_pair_forces_complement CW e hw ol cof high gen eg s pS fS tp sp (by
    intro t h st hn y fy
    exact (signs t h st hn y fy).1.trans ((show X.mem (r.map (t.i.map y)) (a.map A) ↔ ¬¬X.mem (r.map (t.i.map y)) (a.map A) from ⟨fun h n=>n h,Classical.byContradiction⟩).trans (not_congr (signs t h st hn y fy).2.symm)))
  have realAfter (x:X.Domain)(xr:X.mem x (a.map Rm)):
      ∃t:Stage,W.MemberSubset s.α t.α∧∃ h:FullMap s.model t.model,SameStageNames s t h∧∃ y,
        Fn0_d (t.j.map w) (t.j.map w) y∧r.map (t.i.map y)=x:=by
    obtain ⟨u,uR,ux⟩:=(a.full Rm x).mp xr
    have uf:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 u).mp uR)
    have fx:=image_fn0_weak_l (ZF.modelsKP ZM) ZX.1 a.map a.inj a.full uf
    have wEq:j.map w=a.map ω:=(rg _ _ (eg _)).symm.trans ((congrArg r.map (s.square w)).symm.trans we)
    have fx':Fn0_d (j.map w) (j.map w) x:=wEq.symm ▸ ux ▸ fx
    obtain ⟨t,y,ty,yf⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg fx' ((bounded x).mp xr)
    obtain ⟨v,st,h,hn,z,zf,zt⟩:=vp_native_move_real_after CW j e ZE hw ol s t yf
    exact ⟨v,st,h,hn,z,zf,(congrArg r.map zt).trans ty⟩
  refine ⟨s,κ,Y₀,F₀,oκ,p₀,f₀,T₀,S₀,tp,sp,comp,?_,?_⟩
  · intro x
    constructor
    · intro xa
      have xr: X.mem x (a.map Rm):=(image_subset_iff_l a.map a.inj a.full).mpr sub _ xa
      obtain ⟨t,st,h,hn,y,yf,yx⟩:=realAfter x xr
      exact ⟨t.i.map y,yx,t,st,h,hn,y,yf,rfl,(signs t h st hn y yf).1.mpr (yx.symm ▸ xa)⟩
    · rintro ⟨z,zx,t,st,h,hn,y,yf,yz,yp⟩
      exact (congrArg r.map yz).trans zx ▸ (signs t h st hn y yf).1.mp yp
  · intro x xr
    constructor
    · intro nx
      obtain ⟨t,st,h,hn,y,yf,yx⟩:=realAfter x xr
      exact ⟨t.i.map y,yx,t,st,h,hn,y,yf,rfl,(signs t h st hn y yf).2.mpr (yx.symm ▸ nx)⟩
    · rintro ⟨z,zx,t,st,h,hn,y,yf,yz,yp⟩
      exact (congrArg r.map yz).trans zx ▸ (signs t h st hn y yf).2.mp yp
#print axioms vp_native_move_real_after
#print axioms vp_native_old_scs_homstar
end UltimateL.HODSeat.RelativeDegree.Vopenka
