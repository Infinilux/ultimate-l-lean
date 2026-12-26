import ColumnVpTrackResponse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem track_lift_follows {w Q B J σ u T ν x r : M.Domain} {b : Bool}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (space : Fseq_space_d I w w T) (_sig : M.IsSetFunctionFromTo I σ T w)
    (_uf : M.IsSetFunctionFromTo I u w w) (xf : M.IsSetFunctionFromTo I x w w)
    (rf : M.IsSetFunctionFromTo I r w w) (nf : M.IsSetFunctionFromTo I ν T w)
    (turn : ∀n,M.mem n w→(M.mem n J↔Gm_turn_d I b w n))
    (law : ∀h m,Rd_entry_d h m ν↔M.mem h T∧TrackResponse (M:=M) w B J σ u h m)
    (lift : TwoTrackLift (M:=M) w B J σ x u r)
    (follow : Gm_follows_d I b w ν x) : Gm_follows_d I b w σ r := by
  intro n nw owner t tr m nm
  obtain ⟨t',tf,tr',_⟩ := ds_prefix_l I Z hw rf nw
  obtain rfl := tr.eq Z.1 tr'
  have z := lift n nw t (fn0_of_function_l K tf) ((ds_restrict_iff_l I tf rf.1).mp tr) m nm
  obtain ⟨a,na,one|two⟩ := z
  · obtain ⟨_,p,c,d,tp,cd,ad⟩ := one
    obtain ⟨h,hf,hx,_⟩ := ds_prefix_l I Z hw xf nw
    have reply : TrackResponse (M:=M) w B J σ u h c :=
      ⟨n,nw,fn0_of_function_l K hf,x,r,t,p,d,fn0_of_function_l K xf,
        (ds_restrict_iff_l I hf xf.1).mp hx,fn0_of_function_l K rf,lift,
        fn0_of_function_l K tf,(ds_restrict_iff_l I tf rf.1).mp tr,tp,cd⟩
    have hc := (law h c).mpr ⟨(space h).mpr ⟨n,nw,hf⟩,reply⟩
    obtain rfl := nf.1.2 h a c (follow n nw owner h hx a na) hc
    exact track_digit_unique Z code cd ad ▸ tp
  · exact (two.1 ((turn n nw).mpr owner)).elim

include Z in
theorem track_lift_split {w Q B J σ u T x r : M.Domain} {b : Bool}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (_space : Fseq_space_d I w w T) (_sig : M.IsSetFunctionFromTo I σ T w)
    (uf : M.IsSetFunctionFromTo I u w w) (xf : M.IsSetFunctionFromTo I x w w)
    (rf : M.IsSetFunctionFromTo I r w w)
    (turn : ∀n,M.mem n w→(M.mem n J↔Gm_turn_d I b w n))
    (lift : TwoTrackLift (M:=M) w B J σ x u r) :
    ∃y,M.IsSetFunctionFromTo I y w w∧TwoTracks (M:=M) B r x y∧
      ∀n,M.mem n w→Gm_turn_d I (!b) w n→∀a,Rd_entry_d n a u→Rd_entry_d n a y := by
  obtain ⟨x',y,x'f,yf,law⟩ := two_tracks_split Z code rf
  have same : x=x' := by
    apply (fn0_of_function_l K xf).ext_l Z.1 (fn0_of_function_l K x'f)
    intro n nw
    obtain ⟨t,tf,tr,_⟩ := ds_prefix_l I Z hw rf nw
    obtain ⟨m,mw,nm⟩ := rf.2.2 n nw
    obtain ⟨a,na,one|two⟩ := lift n nw t (fn0_of_function_l K tf)
      ((ds_restrict_iff_l I tf rf.1).mp tr) m nm
    · obtain ⟨_,p,c,d,tp,cd,ad⟩ := one
      obtain ⟨c',d',nc',nd',cd'⟩ := (law n m).mp nm
      exact ⟨a,na,(track_digit_injective Z code ad cd').1.symm ▸ nc'⟩
    · obtain ⟨_,d,nd,ad⟩ := two
      obtain ⟨c',d',nc',nd',cd'⟩ := (law n m).mp nm
      exact ⟨a,na,(track_digit_injective Z code ad cd').1.symm ▸ nc'⟩
  subst x'
  refine ⟨y,yf,law,?_⟩
  intro n nw opp a na
  obtain ⟨t,tf,tr,_⟩ := ds_prefix_l I Z hw rf nw
  obtain ⟨m,mw,nm⟩ := rf.2.2 n nw
  obtain ⟨c,nc,one|two⟩ := lift n nw t (fn0_of_function_l K tf)
    ((ds_restrict_iff_l I tf rf.1).mp tr) m nm
  · have no : ¬M.mem n J := fun nj=>by
      have own := (turn n nw).mp nj
      cases b with
      | false => exact own opp
      | true => exact opp own
    exact (no one.1).elim
  · obtain ⟨_,d,nd,cd⟩ := two
    obtain rfl := uf.1.2 n a d na nd
    obtain ⟨c',d',nc',nd',cd'⟩ := (law n m).mp nm
    exact (track_digit_injective Z code cd cd').2.symm ▸ nd'

#print axioms track_lift_follows
#print axioms track_lift_split
end UltimateL.RouteCol
