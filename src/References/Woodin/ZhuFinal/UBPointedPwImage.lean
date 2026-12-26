import UBPointedSplitImage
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
set_option maxHeartbeats 2200000

theorem vp_sel_image (e : FullMap N M) {w P A U L H x F : N.Domain}
    (np : Npair_d I w P) (space : Fseq_space_d I w w A)
    (split : Split_d I w A P U L H)
    (sel : Sel_d I w P U L H x F) :
    Sel_d J (e.map w) (e.map P) (e.map U) (e.map L) (e.map H) (e.map x) (e.map F) := by
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  have efs := vp_split_image Z W e np split
  have ff := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full sel.1
  have hit a : Hit_d I w P L a x ↔ Hit_d J (e.map w) (e.map P) (e.map L) (e.map a) (e.map x) := by
    constructor
    · rintro ⟨b,ab,bx⟩
      exact ⟨e.map b,(ent a b L).mp ab,(vp_pre_image_iff Z W e np space
        (split.1 b (split.2.1.output_mem_of_pairMember ab))).mp bx⟩
    · rintro ⟨b,ab,bx⟩
      obtain ⟨b0,bu,eb⟩ := (e.full U b).mp (efs.2.1.output_mem_of_pairMember ab)
      subst b
      exact ⟨b0,(ent a b0 L).mpr ab,(vp_pre_image_iff Z W e np space (split.1 b0 bu)).mpr bx⟩
  have step a b : Ws_d I w P L H a b x ↔ Ws_d J (e.map w) (e.map P) (e.map L) (e.map H) (e.map a) (e.map b) (e.map x) :=
    or_congr (and_congr (hit a) (ent a b L)) (and_congr (not_congr (hit a)) (ent a b H))
  refine ⟨ff,fun a b=>⟨?_,?_⟩⟩
  · intro ab
    obtain ⟨a0,au,ea⟩ := (e.full U a).mp (ff.input_mem_of_pairMember ab)
    obtain ⟨b0,bu,eb⟩ := (e.full U b).mp (ff.output_mem_of_pairMember ab)
    subst a
    subst b
    exact ⟨e.mem.mpr au,(step a0 b0).mp ((sel.2 a0 b0).mp ((ent a0 b0 F).mpr ab)).2⟩
  · rintro ⟨au,ws⟩
    have bu := ws.elim (fun h=>efs.2.1.output_mem_of_pairMember h.2)
      (fun h=>efs.2.2.1.output_mem_of_pairMember h.2)
    obtain ⟨a0,a0u,ea⟩ := (e.full U a).mp au
    obtain ⟨b0,b0u,eb⟩ := (e.full U b).mp bu
    subst a
    subst b
    exact (ent a0 b0 F).mp ((sel.2 a0 b0).mpr ⟨a0u,(step a0 b0).mpr ws⟩)

theorem vp_it_image (e : FullMap N M) {w U F a H : N.Domain}
    (hw : N.IsOmega w) (it : It_d I w U F a H) :
    It_d J (e.map w) (e.map U) (e.map F) (e.map a) (e.map H) := by
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  have ff := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full it.1
  refine ⟨ff,?_,?_⟩
  · intro z hz
    obtain ⟨z0,z0e,_⟩ := hw.1.1
    have eq : e.map z0=z := Z.1.eq_of_same_members _ _ fun x=>⟨
      fun xz=>((e.full z0 x).mp xz).elim fun y h=>(z0e y h.1).elim,
      fun xz=>(hz x xz).elim⟩
    exact eq ▸ (ent z0 a H).mp (it.2.1 z0 z0e)
  · intro n m b c succ nb mc
    obtain ⟨n0,n0w,en⟩ := (e.full w n).mp (ff.input_mem_of_pairMember nb)
    obtain ⟨m0,m0w,em⟩ := (e.full w m).mp (ff.input_mem_of_pairMember mc)
    obtain ⟨b0,b0u,eb⟩ := (e.full U b).mp (ff.output_mem_of_pairMember nb)
    obtain ⟨c0,c0u,ec⟩ := (e.full U c).mp (ff.output_mem_of_pairMember mc)
    subst n
    subst m
    subst b
    subst c
    have s0 : N.SuccessorOf m0 n0 := (image_successor_iff_l K0 Z.1 e.map e.inj e.full).mpr succ
    exact (ent b0 c0 F).mp (it.2.2 n0 m0 b0 c0 s0 ((ent n0 b0 H).mpr nb) ((ent m0 c0 H).mpr mc))

theorem vp_walk_image (e : FullMap N M) {w P A U L H x a n b : N.Domain}
    (hw : N.IsOmega w) (np : Npair_d I w P) (space : Fseq_space_d I w w A)
    (split : Split_d I w A P U L H)
    (walk : Walk_d I w P U L H a n b x) :
    Walk_d J (e.map w) (e.map P) (e.map U) (e.map L) (e.map H) (e.map a) (e.map n) (e.map b) (e.map x) := by
  obtain ⟨F,sel,Y,it,nb⟩ := walk
  exact ⟨e.map F,vp_sel_image Z W e np space split sel,e.map Y,vp_it_image Z W e hw it,
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 n b Y).mp nb⟩

theorem vp_pw_image (e : FullMap N M) {w P A U L H a x : N.Domain}
    (hw : N.IsOmega w) (np : Npair_d I w P) (space : Fseq_space_d I w w A)
    (split : Split_d I w A P U L H) (au : N.mem a U)
    (pw : Pw_d I w P U L H a x) :
    Pw_d J (e.map w) (e.map P) (e.map U) (e.map L) (e.map H) (e.map a) (e.map x) := by
  intro n b nw walk
  obtain ⟨n0,n0w,en⟩ := (e.full w n).mp nw
  subst n
  obtain ⟨b0,bw⟩ := walk_exists_l I W hw split au n0w x
  have bw' := vp_walk_image Z W e hw np space split bw
  obtain ⟨F,f⟩ := sel_exists_l J Z (vp_split_image Z W e np split) (e.map x)
  have eq := iv_unique_l J Z (image_omega_kp_l e.map e.inj e.full W K hw) f.1.1
    ((walk_fixed_l J Z.1 f).mp walk) ((walk_fixed_l J Z.1 f).mp bw')
  exact eq.symm ▸ (vp_pre_image_iff Z W e np space (split.1 b0 (walk_bound_l I bw))).mp (pw n0 b0 n0w bw)

#print axioms vp_pw_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
