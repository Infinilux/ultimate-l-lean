import UBPointedLocalPlay
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2400000

theorem vp_rp_image (e : FullMap N M) {w D P y x t : N.Domain}
    (np : Npair_d I w P)
    (yf : N.IsSetFunctionFromTo I y D w)
    (xf : N.IsSetFunctionFromTo I x D w)
    (rp : Rp_d I P y x t) : Rp_d J (e.map P) (e.map y) (e.map x) (e.map t) := by
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  have npi {a b v : N.Domain} (h : Np_d I P a b v) : Np_d J (e.map P) (e.map a) (e.map b) (e.map v) := by
    obtain ⟨p,pp,pv⟩ := h
    exact ⟨e.map p,image_kpair_l e.map e.full pp,(ent p v P).mp pv⟩
  have tf := rp_type_l I W np yf xf rp
  have etf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf
  have eyf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full yf
  have exf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full xf
  obtain ⟨q,qf,qrp⟩ := rp_exists_l J Z (vp_npair_image Z W e np) eyf exf
  have forward i v (iv : Rd_entry_d i v (e.map t)) : Rd_entry_d i v q := by
    obtain ⟨i0,v0,iv0,rfl,rfl⟩ := (image_entries_l e.map e.full rp.1 i v).mp iv
    obtain ⟨a,b,ia,ib,ab⟩ := (rp.2 i0 v0).mp iv0
    exact (qrp.2 _ _).mpr ⟨e.map a,e.map b,(ent i0 a y).mp ia,(ent i0 b x).mp ib,npi ab⟩
  have eq : e.map t=q := by
    apply etf.1.1.eq_of_pairMember_iff Z.1 qf.1.1
    intro i v
    refine ⟨forward i v,fun iv=>?_⟩
    obtain ⟨a,_,ia⟩ := etf.2.2 i (qf.input_mem_of_pairMember iv)
    exact qf.1.2 i a v (forward i a ia) iv ▸ ia
  exact eq.symm ▸ qrp

/-- The paired frame tree constructed in the local model is exactly
the ambient paired frame tree. This is equality of the original tree
object, not merely a statement about the local reals. -/
theorem vp_pointed_frame_tree_image (e : FullMap N M)
    {w R0 F L H z σ P U0 : N.Domain} {R U : M.Domain}
    (real : Baire_d J (e.map w) R) (r0 : Baire_d I w R0)
    (clock : Turns W w L H) (space : Fseq_space_d I w w F)
    (σf : N.IsSetFunctionFromTo I σ F w) (zr : N.mem z R0)
    (np : Npair_d I w P)
    (localLaw : ∀ a,N.mem a U0 ↔ N.mem a F ∧ VpPointedNode W w R0 L H σ z P a)
    (bigLaw : ∀ a,M.mem a U ↔ M.mem a (e.map F) ∧
      VpPointedNode Z (e.map w) R (e.map L) (e.map H) (e.map σ) (e.map z) (e.map P) a) :
    e.map U0=U := by
  have bc := turns_image Z W e clock
  have bs := finite_natural_space_image Z W e clock.hw space
  have bnp := vp_npair_image Z W e np
  have fin {f : N.Domain} (ff : N.IsSetFunctionFromTo I f w w) :
      M.IsSetFunctionFromTo J (e.map f) (e.map w) (e.map w) :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff
  have frame_image {r x y : N.Domain} (fr : VpPointedFrame W w R0 L H σ z r x y) :
      VpPointedFrame Z (e.map w) R (e.map L) (e.map H) (e.map σ) (e.map z) (e.map r) (e.map x) (e.map y) := by
    obtain ⟨rr,xr,yr,follow,rx,ry,xz⟩ := fr
    have rf := (r0.2 r).mp rr
    have xf := (r0.2 x).mp xr
    have yf := (r0.2 y).mp yr
    exact ⟨(real.2 _).mpr (fin rf),(real.2 _).mpr (fin xf),(real.2 _).mpr (fin yf),
      follows_image Z W e clock.hw rf follow,re_image Z W e clock.left.1 rf rx,
      re_image Z W e clock.right.1 rf ry,re_image Z W e clock.left.1 xf xz⟩
  apply Z.1.eq_of_same_members
  intro a
  constructor
  · intro au
    obtain ⟨a0,a0u,rfl⟩ := (e.full U0 a).mp au
    obtain ⟨a0F,r,x,y,t,fr,rp,at'⟩ := (localLaw a0).mp a0u
    have yf := (r0.2 y).mp fr.2.2.1
    have xf := (r0.2 x).mp fr.2.1
    exact (bigLaw _).mpr ⟨e.mem.mpr a0F,e.map r,e.map x,e.map y,e.map t,frame_image fr,
      vp_rp_image Z W e np yf xf rp,(image_subset_iff_l e.map e.inj e.full).mpr at'⟩
  · intro au
    obtain ⟨aF,r,x,y,t,fr,rp,at'⟩ := (bigLaw a).mp au
    obtain ⟨m,mw,af⟩ := (bs a).mp aF
    obtain ⟨a0,ea⟩ := finite_natural_history_image Z W e clock.hw mw (fn0_of_function_l K af)
    obtain ⟨n,nw,hl,hr⟩ := vp_two_clock_bound Z bc mw
    obtain ⟨r',x',y',fr',same⟩ := vp_local_play Z W e real r0 clock space σf zr fr nw
    have yf := (r0.2 y').mp fr'.2.2.1
    have xf := (r0.2 x').mp fr'.2.1
    obtain ⟨t',tf',rp'⟩ := rp_exists_l I W np yf xf
    have bigfr' := frame_image fr'
    have bigrp' := vp_rp_image Z W e np yf xf rp'
    have h := vp_frame_sub_transfer Z real bc bnp af hl hr fr.2.2.2.2.1 fr.2.2.2.2.2.1
      bigfr'.2.2.2.2.1 bigfr'.2.2.2.2.2.1 rp bigrp' same at'
    have sub : N.MemberSubset a0 t' := (image_subset_iff_l e.map e.inj e.full).mp (ea.symm ▸ h)
    have a0F := e.mem.mp (ea.symm ▸ aF)
    exact ea ▸ e.mem.mpr ((localLaw a0).mpr ⟨a0F,r',x',y',t',fr',rp',sub⟩)

#print axioms vp_rp_image
#print axioms vp_pointed_frame_tree_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
