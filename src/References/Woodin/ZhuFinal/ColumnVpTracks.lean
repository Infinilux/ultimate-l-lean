import ColumnVpTrackCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate TwoTracks / twoTracks_m (B r x y) in M :=
  ⟪∀ i m,rd_entry0_sat_l(i,m,r)↔∃a b,rd_entry0_sat_l(i,a,x)∧rd_entry0_sat_l(i,b,y)∧TrackDigit(B,a,b,m)⟫

include Z in
theorem two_tracks_join {w Q B x y : M.Domain} (code : TwoTrackCode Z w Q B)
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w w) :
    ∃r,M.IsSetFunctionFromTo J r w w∧TwoTracks (M:=M) B r x y := by
  obtainₛ (point) r,rf,rr := ⟪i∈w ↦ m∈w | ∃a b,rd_entry0_sat_l(i,a,x)∧rd_entry0_sat_l(i,b,y)∧TrackDigit(B,a,b,m)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := xf.2.2 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.2 i iw
    obtain ⟨m,mw,digit⟩ := track_digit_encode Z code aw bw
    refine ⟨m,mw,⟨a,b,ia,ib,digit⟩,?_⟩
    rintro n ⟨c,d,ic,id,digit'⟩
    obtain rfl := xf.1.2 i a c ia ic
    obtain rfl := yf.1.2 i b d ib id
    exact track_digit_unique Z code digit digit'
  refine ⟨r,rf,fun i m=>(rr i m).trans ⟨And.right,?_⟩⟩
  rintro ⟨a,b,ia,ib,hit⟩
  exact ⟨xf.input_mem_of_pairMember ia,a,b,ia,ib,hit⟩

include Z in
theorem two_tracks_split {w Q B r : M.Domain} (code : TwoTrackCode Z w Q B)
    (rf : M.IsSetFunctionFromTo J r w w) :
    ∃x y,M.IsSetFunctionFromTo J x w w∧M.IsSetFunctionFromTo J y w w∧TwoTracks (M:=M) B r x y := by
  obtainₛ (point) x,xf,xr := ⟪i∈w ↦ a∈w | ∃m b,rd_entry0_sat_l(i,m,r)∧TrackDigit(B,a,b,m)⟫ using J
  case value =>
    intro i iw
    obtain ⟨m,mw,im⟩ := rf.2.2 i iw
    obtain ⟨a,b,aw,bw,ab⟩ := track_digit_decode Z code mw
    refine ⟨a,aw,⟨m,b,im,ab⟩,?_⟩
    rintro c ⟨n,d,in',cd⟩
    obtain rfl := rf.1.2 i m n im in'
    exact (track_digit_injective Z code ab cd).1
  obtainₛ (point) y,yf,yr := ⟪i∈w ↦ b∈w | ∃m a,rd_entry0_sat_l(i,m,r)∧TrackDigit(B,a,b,m)⟫ using J
  case value =>
    intro i iw
    obtain ⟨m,mw,im⟩ := rf.2.2 i iw
    obtain ⟨a,b,aw,bw,ab⟩ := track_digit_decode Z code mw
    refine ⟨b,bw,⟨m,a,im,ab⟩,?_⟩
    rintro d ⟨n,c,in',cd⟩
    obtain rfl := rf.1.2 i m n im in'
    exact (track_digit_injective Z code ab cd).2
  refine ⟨x,y,xf,yf,fun i m=>⟨?_,?_⟩⟩
  · intro im
    obtain ⟨a,b,aw,bw,ab⟩ := track_digit_decode Z code (rf.output_mem_of_pairMember im)
    exact ⟨a,b,(xr i a).mpr ⟨rf.input_mem_of_pairMember im,m,b,im,ab⟩,
      (yr i b).mpr ⟨rf.input_mem_of_pairMember im,m,a,im,ab⟩,ab⟩
  · rintro ⟨a,b,ia,ib,ab⟩
    obtain ⟨_,m',d,im',ad⟩ := (xr i a).mp ia
    obtain ⟨_,n,c,in',cb⟩ := (yr i b).mp ib
    obtain rfl := rf.1.2 i m' n im' in'
    obtain rfl := (track_digit_injective Z code ad cb).2
    exact track_digit_unique Z code ad ab ▸ im'

include Z in
theorem two_tracks_read {w Q B r x y i a b m : M.Domain} (_code : TwoTrackCode Z w Q B)
    (_rf : M.IsSetFunctionFromTo J r w w)
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w w)
    (law : TwoTracks (M:=M) B r x y)
    (im : Rd_entry_d i m r) (ia : Rd_entry_d i a x) (ib : Rd_entry_d i b y) :
    TrackDigit (M:=M) B a b m := by
  obtain ⟨a',b',ia',ib',hit⟩ := (law i m).mp im
  obtain rfl := xf.1.2 i a a' ia ia'
  obtain rfl := yf.1.2 i b b' ib ib'
  exact hit

#print axioms two_tracks_join
#print axioms two_tracks_split
end UltimateL.RouteCol
