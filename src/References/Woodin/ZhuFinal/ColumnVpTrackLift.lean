import ColumnVpTracks
import UltimateL_Intro_GameBattle
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LiftReply / liftReply_m (B J σ x u n h m) in M :=
  ⟪∃a,rd_entry0_sat_l(n,a,x)∧
    ((n∈J∧∃p c z,rd_entry0_sat_l(h,p,σ)∧TrackDigit(B,c,z,p)∧TrackDigit(B,a,z,m))∨
    (n∉J∧∃z,rd_entry0_sat_l(n,z,u)∧TrackDigit(B,a,z,m)))⟫
set_predicate TwoTrackLift / twoTrackLift_m (w B J σ x u r) in M :=
  ⟪∀n∈w,∀h,fn0_sat_l(n,w,h)→h⊆r→∀m,rd_entry0_sat_l(n,m,r)→LiftReply(B,J,σ,x,u,n,h,m)⟫

include Z in
theorem lift_reply_exists {w Q B J σ x u T n h : M.Domain}
    (code : TwoTrackCode Z w Q B) (sig : M.IsSetFunctionFromTo I σ T w)
    (xf : M.IsSetFunctionFromTo I x w w) (uf : M.IsSetFunctionFromTo I u w w)
    (nw : M.mem n w) (ht : M.mem h T) :
    ∃m,M.mem m w∧LiftReply (M:=M) B J σ x u n h m := by
  obtain ⟨a,aw,na⟩ := xf.2.2 n nw
  by_cases nj : M.mem n J
  · obtain ⟨p,pw,hp⟩ := sig.2.2 h ht
    obtain ⟨c,z,cw,zw,cz⟩ := track_digit_decode Z code pw
    obtain ⟨m,mw,az⟩ := track_digit_encode Z code aw zw
    exact ⟨m,mw,a,na,.inl ⟨nj,p,c,z,hp,cz,az⟩⟩
  · obtain ⟨z,zw,nz⟩ := uf.2.2 n nw
    obtain ⟨m,mw,az⟩ := track_digit_encode Z code aw zw
    exact ⟨m,mw,a,na,.inr ⟨nj,z,nz,az⟩⟩

include Z in
theorem lift_reply_unique {w Q B J σ x u T n h m m' : M.Domain}
    (code : TwoTrackCode Z w Q B) (sig : M.IsSetFunctionFromTo I σ T w)
    (xf : M.IsSetFunctionFromTo I x w w) (uf : M.IsSetFunctionFromTo I u w w)
    (one : LiftReply (M:=M) B J σ x u n h m)
    (two : LiftReply (M:=M) B J σ x u n h m') : m=m' := by
  obtain ⟨a,na,one'⟩ := one
  obtain ⟨a',na',two'⟩ := two
  obtain rfl := xf.1.2 n a a' na na'
  rcases one' with left|right <;> rcases two' with left'|right'
  · obtain ⟨_,p,c,z,hp,cz,az⟩ := left
    obtain ⟨_,p',c',z',hp',cz',az'⟩ := left'
    obtain rfl := sig.1.2 h p p' hp hp'
    obtain rfl := (track_digit_injective Z code cz cz').2
    exact track_digit_unique Z code az az'
  · exact (right'.1 left.1).elim
  · exact (right.1 left'.1).elim
  · obtain ⟨_,z,nz,az⟩ := right
    obtain ⟨_,z',nz',az'⟩ := right'
    obtain rfl := uf.1.2 n z z' nz nz'
    exact track_digit_unique Z code az az'

include Z in
theorem two_track_lift_exists {w Q B J σ x u T : M.Domain}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T)
    (sig : M.IsSetFunctionFromTo I σ T w)
    (xf : M.IsSetFunctionFromTo I x w w) (uf : M.IsSetFunctionFromTo I u w w) :
    ∃r,M.IsSetFunctionFromTo I r w w∧TwoTrackLift (M:=M) w B J σ x u r := by
  obtainₛ (point) τ,tf,tr := ⟪h∈T ↦ m∈w | ∃n∈w,fn0_sat_l(n,w,h)∧LiftReply(B,J,σ,x,u,n,h,m)⟫ using I
  case value =>
    intro h ht
    obtain ⟨n,nw,hn⟩ := (space h).mp ht
    obtain ⟨m,mw,reply⟩ := lift_reply_exists Z code sig xf uf nw ht
    refine ⟨m,mw,⟨n,nw,fn0_of_function_l K hn,reply⟩,?_⟩
    rintro m' ⟨n',_,hn',reply'⟩
    obtain rfl := hn.2.1.eq Z.1 (fn0_function_l K hn').2.1
    exact lift_reply_unique Z code sig xf uf reply reply'
  obtain ⟨r,rf,fol,fol'⟩ := clash Z hw space tf tf
  refine ⟨r,rf,?_⟩
  intro n nw h hn hr m nm
  have rest := (ds_restrict_iff_l I (fn0_function_l K hn) rf.1).mpr hr
  have hm : Rd_entry_d h m τ := by
    by_cases b : Gm_even_d I w n
    · exact fol n nw b h rest m nm
    · exact fol' n nw b h rest m nm
  obtain ⟨_,n',n'w,hn',reply⟩ := (tr h m).mp hm
  obtain rfl := (fn0_function_l K hn).2.1.eq Z.1 (fn0_function_l K hn').2.1
  exact reply

#print axioms two_track_lift_exists
end UltimateL.RouteCol
