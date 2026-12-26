import ColumnVpPrestraImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure SteeringBase (S w Q B L H : M.Domain) : Prop where
  code : TwoTrackCode Z w Q B
  clock : Turns Z w L H
  localRead : ∀x T (seed : Seed (M:=M) S x T),
    let W := la_model_zf_l T Z seed.transitive
    ∃ w' Q' B' L' H' : (relativeModel Z T).Domain,
      w'.val=w∧Q'.val=Q∧B'.val=B∧L'.val=L∧H'.val=H∧TwoTrackCode W w' Q' B'∧Turns W w' L' H'

theorem steering_base_exists {S w : M.Domain} (hw : M.IsOmega w) :
    ∃Q B L H,SteeringBase Z S w Q B L H := by
  obtain ⟨U,seed⟩ := seed_exists Z S S
  let W := la_model_zf_l U Z seed.transitive
  let N := relativeModel Z U
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : v.val=w := (hw.eq_l Z.1 (image_omega_kp_l i.map i.inj i.full W K vw)).symm
  obtain ⟨Q,B,code⟩ := two_track_code_exists W vw
  obtain ⟨L,H,clock⟩ := turns_exist W vw
  refine ⟨Q.val,B.val,L.val,H.val,eq ▸ two_track_code_image Z W i code,eq ▸ turns_image Z W i clock,?_⟩
  intro x T seed' W'
  obtain ⟨j,comm⟩ := relative_mono_map Z seed (seed'.contains_left Z) (seed'.contains_left Z) seed'.transitive
  exact ⟨j.map v,j.map Q,j.map B,j.map L,j.map H,(comm v).trans eq,comm Q,comm B,comm L,comm H,
    two_track_code_image W' W j code,turns_image W' W j clock⟩

include Z in
theorem two_tracks_split_unique {w Q B r x y x' y' : M.Domain}
    (code : TwoTrackCode Z w Q B) (rf : M.IsSetFunctionFromTo I r w w)
    (xf : M.IsSetFunctionFromTo I x w w) (yf : M.IsSetFunctionFromTo I y w w)
    (x'f : M.IsSetFunctionFromTo I x' w w) (y'f : M.IsSetFunctionFromTo I y' w w)
    (left : TwoTracks (M:=M) B r x y) (right : TwoTracks (M:=M) B r x' y') : x=x'∧y=y' := by
  have same (i : M.Domain) (iw : M.mem i w) : ∃a b,Rd_entry_d i a x∧Rd_entry_d i a x'∧Rd_entry_d i b y∧Rd_entry_d i b y' := by
    obtain ⟨m,_,im⟩ := rf.2.2 i iw
    obtain ⟨a,b,ia,ib,ab⟩ := (left i m).mp im
    obtain ⟨a',b',ia',ib',ab'⟩ := (right i m).mp im
    obtain ⟨rfl,rfl⟩ := track_digit_injective Z code ab ab'
    exact ⟨a,b,ia,ia',ib,ib'⟩
  exact ⟨(fn0_of_function_l K xf).ext_l Z.1 (fn0_of_function_l K x'f) (fun i iw=>by
    obtain ⟨a,b,ia,ia',ib,ib'⟩ := same i iw
    exact ⟨a,ia,ia'⟩),
    (fn0_of_function_l K yf).ext_l Z.1 (fn0_of_function_l K y'f) (fun i iw=>by
      obtain ⟨a,b,ia,ia',ib,ib'⟩ := same i iw
      exact ⟨b,ib,ib'⟩)⟩

theorem relative_track_split {S w Q B L H r x y : M.Domain} (base : SteeringBase Z S w Q B L H)
    (rf : M.IsSetFunctionFromTo I r w w) (xf : M.IsSetFunctionFromTo I x w w) (yf : M.IsSetFunctionFromTo I y w w)
    (law : TwoTracks (M:=M) B r x y) : RelLe S x r ∧ RelLe S y r := by
  obtain ⟨T,seed⟩ := seed_exists Z S r
  let W := la_model_zf_l T Z seed.transitive
  let i : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let r' : (relativeModel Z T).Domain := ⟨r,seed.contains_right Z⟩
  obtain ⟨w',Q',B',L',H',ww,qq,bb,ll,hh,c,clock⟩ := base.localRead r T seed
  have rf' := function_down Z W i (show M.IsSetFunctionFromTo I (i.map r') (i.map w') (i.map w') from by
    rw [show i.map w'=w from ww]
    exact rf)
  obtain ⟨x',y',xf',yf',law'⟩ := two_tracks_split W c rf'
  have Xf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full xf'
  have Yf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full yf'
  have hit := two_tracks_image Z W i c rf' xf' yf' law'
  rw [show i.map w'=w from ww] at Xf Yf
  rw [show i.map B'=B from bb] at hit
  have eq := two_tracks_split_unique Z base.code rf xf yf Xf Yf law hit
  change x=x'.val∧y=y'.val at eq
  exact ⟨(rel_le_seed Z seed).mpr (eq.1.symm ▸ x'.property),(rel_le_seed Z seed).mpr (eq.2.symm ▸ y'.property)⟩

#print axioms steering_base_exists
#print axioms relative_track_split
end UltimateL.RouteCol
