import UltimateL_WoodinGHTraceDCDecoder

/-! Take one path upstairs in the serial refinement, and recover only the
sequence of finite controlling parameters downstairs. No sequence of
arbitrary sets or of ordinal indices is moved through the full map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

variable {L D T a : N.Domain}

include W C in
theorem gh_control_image {x s y : N.Domain} :
    GhControl (N:=N) D x s y ↔ GhControl (N:=M) (e.map D) (e.map x) (e.map s) (e.map y) := by
  have im := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  obtain ⟨p,pp⟩ := I.total x s
  constructor
  · rintro ⟨q,pr,qy⟩
    exact ⟨e.map q,image_kpair_l e.map e.full pr,(im q y D).mp qy⟩
  · rintro ⟨q,pr,qy⟩
    have eq := J.unique pr (image_kpair_l e.map e.full pp)
    exact ⟨p,pp,(im p y D).mpr (eq ▸ qy)⟩

include W C in
set_option maxHeartbeats 1800000 in
theorem gh_controlled_path (upper : M.IsOmega (e.map w))
    (closed : GhOmegaClosed e w L) (ax : N.mem a X) (control : GhControlled (N:=N) X T L D) :
    ∃ F h, Fn0_d (e.map w) (e.map X) F ∧ Fn0_d w L h ∧
      (∀ o, (∀ z, ¬ M.mem z o) → Rd_entry_d o (e.map a) F) ∧
      ∀ i j x y s, N.SuccessorOf j i → Rd_entry_d (e.map i) (e.map x) F →
        Rd_entry_d (e.map j) (e.map y) F → Rd_entry_d i s h → GhControl (N:=N) D x s y := by
  let X' := e.map X
  let w' := e.map w
  let D' := e.map D
  let L' := e.map L
  obtainₛ Q,_rel,q := ⟪x,y ∈ X' | ∃ s ∈ L', GhControl(D',x,s,y)⟫ using J
  have total x (xx : M.mem x X') : ∃ y, M.mem y X' ∧ Rd_entry_d x y Q := by
    obtain ⟨u,ux,rfl⟩ := (e.full X x).mp xx
    obtain ⟨s,sl,v,act⟩ := control.serial u ux
    have vx := e.mem.mpr (control.sound u s v act).1
    exact ⟨_,vx,(q _ _).mpr ⟨xx,vx,e.map s,e.mem.mpr sl,(gh_control_image W C e).mp act⟩⟩
  obtain ⟨F,fn,first,step⟩ := ZFC.dc_l J C upper X' Q (e.map a) (e.mem.mpr ax) total
  obtainₛ U,un := ⟪w' ∪ L'⟫
  obtainₛ A,_ar,read := ⟪i,s ∈ U | ∃ j x y, KP.succ0_sat_l(j,i) ∧
    rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧ GhControl(D',x,s,y)⟫ using J
  have all i (iw : M.mem i w') : ∃ s, M.mem s L' ∧ Rd_entry_d i s A := by
    obtain ⟨j,succ,jw⟩ := upper.1.2 i iw
    obtain ⟨x,_,ix⟩ := fn.2.2 i iw
    obtain ⟨y,_,jy⟩ := fn.2.2 j jw
    obtain ⟨_,_,s,sl,act⟩ := (q x y).mp (step i j x y succ ix jy)
    exact ⟨s,sl,(read i s).mpr ⟨(un i).mpr (.inl iw),(un s).mpr (.inr sl),j,x,y,succ,ix,jy,act⟩⟩
  obtain ⟨H,hf,pass⟩ := ZFC.uniformize_l J C all
  obtain ⟨h,fh,pull⟩ := closed H (fn0_of_function_l K hf)
  refine ⟨F,h,fn0_of_function_l K fn,fh,first,?_⟩
  intro i j x y s succ ix jy is'
  obtain ⟨_,_,j',x',y',succ',ix',jy',act⟩ := (read _ _).mp (pass _ _ (pull i s is'))
  have eq := Structure.SuccessorOf.eq Z.1 succ' (image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 succ)
  subst j'
  obtain rfl := fn.1.2 _ _ _ ix ix'
  obtain rfl := fn.1.2 _ _ _ jy jy'
  exact (gh_control_image W C e).mpr act

#print axioms gh_controlled_path
end UltimateL.Intro.RankMarker
