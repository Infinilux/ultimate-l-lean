import UBPointedFrameImage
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
set_option maxHeartbeats 2000000

theorem vp_fp_image (e : FullMap N M) {w P a s t : N.Domain}
    (np : Npair_d I w P) (fp : Fp_d I w P a s t) :
    Fp_d J (e.map w) (e.map P) (e.map a) (e.map s) (e.map t) := by
  obtain ⟨n,nw,sf,tf,rp⟩ := fp
  exact ⟨e.map n,e.mem.mpr nw,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full sf,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf,
    vp_rp_image Z W e np sf tf rp⟩

theorem vp_inc_image (e : FullMap N M) {s t : N.Domain}
    (inc : Inc_d I s t) : Inc_d J (e.map s) (e.map t) := by
  obtain ⟨i,a,b,ia,ib,ne⟩ := inc
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  exact ⟨e.map i,e.map a,e.map b,(ent i a s).mp ia,(ent i b t).mp ib,fun h=>ne (e.inj h)⟩

theorem vp_pin_image (e : FullMap N M) {w P a b : N.Domain}
    (np : Npair_d I w P) (pin : Pin_d I w P a b) :
    Pin_d J (e.map w) (e.map P) (e.map a) (e.map b) := by
  obtain ⟨s,t,u,v,fp,fq,bad⟩ := pin
  exact ⟨e.map s,e.map t,e.map u,e.map v,vp_fp_image Z W e np fp,
    vp_fp_image Z W e np fq,vp_inc_image Z W e bad⟩

theorem vp_pin_down (e : FullMap N M) {w P F a b : N.Domain}
    (np : Npair_d I w P) (space : Fseq_space_d I w w F)
    (aF : N.mem a F) (bF : N.mem b F)
    (pin : Pin_d J (e.map w) (e.map P) (e.map a) (e.map b)) :
    Pin_d I w P a b := by
  obtain ⟨s,t,p⟩ := fp_decode_l I W space np aF
  obtain ⟨u,v,q⟩ := fp_decode_l I W space np bF
  obtain ⟨s',t',u',v',fp,fq,inc⟩ := pin
  obtain ⟨eqs,eqt⟩ := fp_unique_l J Z.1 (vp_npair_image Z W e np) (vp_fp_image Z W e np p) fp
  obtain ⟨equ,eqv⟩ := fp_unique_l J Z.1 (vp_npair_image Z W e np) (vp_fp_image Z W e np q) fq
  have inc' : Inc_d J (e.map s) (e.map u) := eqs.symm ▸ equ.symm ▸ inc
  obtain ⟨i,x,y,ix,iy,ne⟩ := inc'
  obtain ⟨_,_,sf⟩ := (space s).mp (fp_type_l I W space np p).2.1
  obtain ⟨_,_,uf⟩ := (space u).mp (fp_type_l I W space np q).2.1
  obtain ⟨i0,x0,ix0,rfl,rfl⟩ := (image_entries_l e.map e.full sf.1.1 _ _).mp ix
  obtain ⟨i1,y0,iy0,ei,ey⟩ := (image_entries_l e.map e.full uf.1.1 _ _).mp iy
  have eii := e.inj ei
  subst i1
  refine ⟨s,t,u,v,p,q,i0,x0,y0,ix0,iy0,?_⟩
  intro h
  exact ne (ey ▸ congrArg e.map h)

theorem vp_splitting_down (e : FullMap N M) {w P F U : N.Domain}
    (np : Npair_d I w P) (space : Fseq_space_d I w w F)
    (sub : N.MemberSubset U F)
    (split : ∀ a,M.mem a (e.map U) → Sp_d J (e.map w) (e.map P) (e.map U) a) :
    ∀ a,N.mem a U → Sp_d I w P U a := by
  intro a au
  obtain ⟨_,b,c,bu,cu,ab,ac,pin⟩ := split (e.map a) (e.mem.mpr au)
  obtain ⟨b0,b0u,eb⟩ := (e.full U b).mp bu
  subst b
  obtain ⟨c0,c0u,ec⟩ := (e.full U c).mp cu
  subst c
  exact ⟨au,b0,c0,b0u,c0u,(image_subset_iff_l e.map e.inj e.full).mp ab,
    (image_subset_iff_l e.map e.inj e.full).mp ac,
    vp_pin_down Z W e np space (sub b0 b0u) (sub c0 c0u) pin⟩

theorem vp_split_image (e : FullMap N M) {w P F U L H : N.Domain}
    (np : Npair_d I w P) (split : Split_d I w F P U L H) :
    Split_d J (e.map w) (e.map F) (e.map P) (e.map U) (e.map L) (e.map H) := by
  have el := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full split.2.1
  have eh := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full split.2.2.1
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr split.1,el,eh,?_⟩
  intro a b c ab ac
  obtain ⟨a0,b0,ab0,rfl,rfl⟩ := (image_entries_l e.map e.full split.2.1.1.1 _ _).mp ab
  obtain ⟨a1,c0,ac0,ea,ec⟩ := (image_entries_l e.map e.full split.2.2.1.1.1 _ _).mp ac
  have eq := e.inj ea
  subst a1
  subst c
  obtain ⟨ab,ac,pin⟩ := split.2.2.2 a0 b0 c0 ab0 ac0
  exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr ab,(image_subset_iff_l e.map e.inj e.full).mpr ac,
    vp_pin_image Z W e np pin⟩

theorem vp_pre_image_iff (e : FullMap N M) {w P F a x : N.Domain}
    (np : Npair_d I w P) (space : Fseq_space_d I w w F) (aF : N.mem a F) :
    Pre_d I w P a x ↔ Pre_d J (e.map w) (e.map P) (e.map a) (e.map x) := by
  obtain ⟨s,t,fp⟩ := fp_decode_l I W space np aF
  exact (pre_iff_l I W.1 np fp).trans
    ((image_subset_iff_l e.map e.inj e.full).symm.trans
      (pre_iff_l J Z.1 (vp_npair_image Z W e np) (vp_fp_image Z W e np fp)).symm)

#print axioms vp_splitting_down
#print axioms vp_split_image
#print axioms vp_pre_image_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
