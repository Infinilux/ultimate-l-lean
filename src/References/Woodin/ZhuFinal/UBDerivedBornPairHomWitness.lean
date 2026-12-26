import UBDerivedHomOldSCS
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Sealing.Measure
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 6500000
include CW ZX in
/-- Exact born pair with actual signs at every later proper stage
gives the required symmetric Hom witness for the SAME selected
old real set. Neither sign is merely a final-collapse projection. -/
theorem vp_born_pair_hom_witness
    (hw : W.IsOmega w) (ol : W.IsOrdinal lam)
    (high : Levy Z w lam K P R) (gen : Generic_d W P R P G)
    (eg : ∀a,Gval_d W P R P G a (e.map a))
    (r : FullMap E X) (rg : ∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {A Rstar : X.Domain}
    (sub : X.MemberSubset A Rstar)
    (real : ∀x,X.mem x Rstar→Fn0_d (j.map w) (j.map w) x)
    (bounded : ∀x,X.mem x Rstar↔VpNativeBoundedReal Z j w lam f x)
    (s : Stage) {κ Y F : W.Domain}
    (ord : W.IsOrdinal κ) (pair : W.IsCartesianProduct I Y w κ) (fs : Fseq_space_d I w Y F)
    {T S : s.model.Domain}
    (tt : Tree_d (s.j.map F) T) (st : Tree_d (s.j.map F) S)
    (comp : ∀Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) (s.j.map Y) (s.j.map F) T S)
    (signs : ∀t : Stage,∀ h:FullMap s.model t.model,
      W.MemberSubset s.α t.α→SameStageNames s t h→∀y,
      Fn0_d (t.j.map w) (t.j.map w) y→
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
        (h.map (s.j.map Y)) (h.map (s.j.map F)) (h.map T) y↔X.mem (r.map (t.i.map y)) A) ∧
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
        (h.map (s.j.map Y)) (h.map (s.j.map F)) (h.map S) y↔¬X.mem (r.map (t.i.map y)) A)) :
    VpSymmetricHomWitness CW (w:=w) (lam:=lam) j e A Rstar r := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  have realAfter (x:X.Domain)(xr:X.mem x Rstar):
      ∃t:Stage,W.MemberSubset s.α t.α∧∃ h:FullMap s.model t.model,SameStageNames s t h∧∃ y,
        Fn0_d (t.j.map w) (t.j.map w) y∧r.map (t.i.map y)=x := by
    obtain ⟨t,y,ty,yf⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg (real x xr) ((bounded x).mp xr)
    obtain ⟨v,st,h,hn,z,zf,zt⟩:=vp_native_move_real_after CW j e ZE hw ol s t yf
    exact ⟨v,st,h,hn,z,zf,(congrArg r.map zt).trans ty⟩
  refine ⟨s,κ,Y,F,ord,pair,fs,T,S,tt,st,comp,?_,?_⟩
  · intro x
    constructor
    · intro xa
      obtain ⟨t,st,h,hn,y,yf,yx⟩:=realAfter x (sub _ xa)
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

#print axioms vp_born_pair_hom_witness
end UltimateL.HODSeat.RelativeDegree.Vopenka
