import ColumnVpTrackFollows
import UBRelativeDegreeCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
local_alias "J" => kp_pair_l KN
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1

include Z W in
theorem two_track_code_image {w Q B : N.Domain} (code : TwoTrackCode W w Q B) :
    TwoTrackCode Z (e.map w) (e.map Q) (e.map B) := by
  have pQ := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full code.prod
  have inj := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full code.bij.1
  refine ⟨pQ,inj,?_⟩
  intro m mw
  obtain ⟨m',mw',rfl⟩ := (e.full w m).mp mw
  obtain ⟨q,qQ,qm⟩ := code.bij.2 m' mw'
  exact ⟨e.map q,e.mem.mpr qQ,(ent q m' B).mp qm⟩

include Z W in
theorem track_digit_image {w Q B a b m : N.Domain} (code : TwoTrackCode W w Q B) :
    TrackDigit (M:=N) B a b m↔TrackDigit (M:=M) (e.map B) (e.map a) (e.map b) (e.map m) := by
  constructor
  · rintro ⟨q,qa,qm⟩
    exact ⟨e.map q,image_kpair_l e.map e.full qa,(ent q m B).mp qm⟩
  · rintro ⟨q,qa,qm⟩
    have big := two_track_code_image Z W e code
    obtain ⟨q',qQ,rfl⟩ := (e.full Q q).mp (big.bij.1.1.input_mem_of_pairMember qm)
    exact ⟨q',(image_kpair_iff_l KN Z.1 e.map e.inj e.full).mpr qa,(ent q' m B).mpr qm⟩

include Z W in
theorem track_fn_image {w X f : N.Domain} (fn : Fn0_d w X f) :
    Fn0_d (e.map w) (e.map X) (e.map f) :=
  fn0_of_function_l K (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full (fn0_function_l KN fn))

theorem track_subset_image {a b : N.Domain} (sub : N.MemberSubset a b) :
    M.MemberSubset (e.map a) (e.map b) := by
  intro x xa
  obtain ⟨x',x'a,rfl⟩ := (e.full a x).mp xa
  exact e.mem.mpr (sub x' x'a)

include Z W in
theorem lift_reply_image {w Q B A σ x u n h m : N.Domain}
    (code : TwoTrackCode W w Q B)
    (reply : LiftReply (M:=N) B A σ x u n h m) :
    LiftReply (M:=M) (e.map B) (e.map A) (e.map σ) (e.map x) (e.map u) (e.map n) (e.map h) (e.map m) := by
  obtain ⟨a,na,one|two⟩ := reply
  · obtain ⟨nA,p,c,z,hp,cz,az⟩ := one
    exact ⟨e.map a,(ent n a x).mp na,.inl ⟨e.mem.mpr nA,e.map p,e.map c,e.map z,(ent h p σ).mp hp,
      (track_digit_image Z W e code).mp cz,(track_digit_image Z W e code).mp az⟩⟩
  · obtain ⟨nA,z,nz,az⟩ := two
    exact ⟨e.map a,(ent n a x).mp na,.inr ⟨fun h=>nA (e.mem.mp h),e.map z,(ent n z u).mp nz,
      (track_digit_image Z W e code).mp az⟩⟩

include Z W in
theorem track_lift_image {w Q B A σ x u r : N.Domain}
    (hw : N.IsOmega w) (code : TwoTrackCode W w Q B)
    (rf : N.IsSetFunctionFromTo J r w w)
    (lift : TwoTrackLift (M:=N) w B A σ x u r) :
    TwoTrackLift (M:=M) (e.map w) (e.map B) (e.map A) (e.map σ) (e.map x) (e.map u) (e.map r) := by
  intro n nw h hf hr m nm
  obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
  have rM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full rf
  obtain ⟨m',mw,rfl⟩ := (e.full w m).mp (rM.output_mem_of_pairMember nm)
  obtain ⟨t,tf,tr,_⟩ := ds_prefix_l J W hw rf iw
  have trM := image_restriction_l W Z e.map e.inj e.full rf.1.1 tr
  have hrM := (ds_restrict_iff_l I (fn0_function_l K hf) rM.1).mpr hr
  obtain rfl := hrM.eq Z.1 trM
  exact lift_reply_image Z W e code (lift i iw t (fn0_of_function_l KN tf) ((ds_restrict_iff_l J tf rf.1).mp tr)
    m' ((ent i m' r).mpr nm))

include Z W in
theorem track_response_image {w Q B A σ u h m : N.Domain}
    (hw : N.IsOmega w) (code : TwoTrackCode W w Q B)
    (reply : TrackResponse (M:=N) w B A σ u h m) :
    TrackResponse (M:=M) (e.map w) (e.map B) (e.map A) (e.map σ) (e.map u) (e.map h) (e.map m) := by
  obtain ⟨n,nw,hf,x,r,t,p,z,xf,hx,rf,lift,tf,tr,tp,hit⟩ := reply
  exact ⟨e.map n,e.mem.mpr nw,track_fn_image Z W e hf,e.map x,e.map r,e.map t,e.map p,e.map z,
    track_fn_image Z W e xf,track_subset_image e hx,track_fn_image Z W e rf,
    track_lift_image Z W e hw code (fn0_function_l KN rf) lift,
    track_fn_image Z W e tf,track_subset_image e tr,(ent t p σ).mp tp,(track_digit_image Z W e code).mp hit⟩

#print axioms track_response_image
end UltimateL.RouteCol
