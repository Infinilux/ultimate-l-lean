import ColumnVpTrackPrestrategy
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "KN" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l KN
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1

include Z W in
theorem two_tracks_image {w Q B r x y : N.Domain} (code : TwoTrackCode W w Q B)
    (rf : N.IsSetFunctionFromTo J r w w)
    (xf : N.IsSetFunctionFromTo J x w w) (yf : N.IsSetFunctionFromTo J y w w)
    (law : TwoTracks (M:=N) B r x y) :
    TwoTracks (M:=M) (e.map B) (e.map r) (e.map x) (e.map y) := by
  have rM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full rf
  have xM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full xf
  have yM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full yf
  intro i m
  constructor
  · intro im
    obtain ⟨i',iw,rfl⟩ := (e.full w i).mp (rM.input_mem_of_pairMember im)
    obtain ⟨m',mw,rfl⟩ := (e.full w m).mp (rM.output_mem_of_pairMember im)
    obtain ⟨a,b,ia,ib,hit⟩ := (law i' m').mp ((ent i' m' r).mpr im)
    exact ⟨e.map a,e.map b,(ent i' a x).mp ia,(ent i' b y).mp ib,(track_digit_image Z W e code).mp hit⟩
  · rintro ⟨a,b,ia,ib,hit⟩
    obtain ⟨i',iw,rfl⟩ := (e.full w i).mp (xM.input_mem_of_pairMember ia)
    obtain ⟨a',aw,rfl⟩ := (e.full w a).mp (xM.output_mem_of_pairMember ia)
    obtain ⟨b',bw,rfl⟩ := (e.full w b).mp (yM.output_mem_of_pairMember ib)
    obtain ⟨m',mw,rfl⟩ := (e.full w m).mp (track_digit_bounds Z (two_track_code_image Z W e code) hit).2.2
    exact (ent i' m' r).mp ((law i' m').mpr ⟨a',b',(ent i' a' x).mpr ia,(ent i' b' y).mpr ib,
      (track_digit_image Z W e code).mpr hit⟩)

include Z W in
theorem track_prestra_at_image {w Q B A L H σ T y ν : N.Domain}
    (hw : N.IsOmega w) (code : TwoTrackCode W w Q B)
    (clock : Turns W w L H) (space : Fseq_space_d J w w T)
    (sf : N.IsSetFunctionFromTo J σ T w) (_yf : N.IsSetFunctionFromTo J y w w)
    (law : TrackPrestrategyAt W w B A L H σ T y ν) :
    TrackPrestrategyAt Z (e.map w) (e.map B) (e.map A) (e.map L) (e.map H) (e.map σ) (e.map T) (e.map y) (e.map ν) := by
  obtain ⟨u,uf,lr,hr,nf,read⟩ := law
  have uM := fn0_function_l K (track_fn_image Z W e uf)
  have nM := fn0_function_l K (track_fn_image Z W e nf)
  have sM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full sf
  have wM := image_omega_kp_l e.map e.inj e.full W K hw
  have TM : Fseq_space_d I (e.map w) (e.map w) (e.map T) := fun t=>(finite_natural_space_image Z W e hw space t)
  refine ⟨e.map u,track_fn_image Z W e uf,
    re_image Z W e clock.left.1 (fn0_function_l KN uf) lr,
    re_image Z W e clock.right.1 (fn0_function_l KN uf) hr,
    track_fn_image Z W e nf,?_⟩
  intro h m
  constructor
  · intro hm
    obtain ⟨h',ht,rfl⟩ := (e.full T h).mp (nM.input_mem_of_pairMember hm)
    obtain ⟨m',mw,rfl⟩ := (e.full w m).mp (nM.output_mem_of_pairMember hm)
    exact ⟨e.mem.mpr ht,track_response_image Z W e hw code ((read h' m').mp ((ent h' m' ν).mpr hm)).2⟩
  · rintro ⟨ht,reply⟩
    obtain ⟨h',ht',rfl⟩ := (e.full T h).mp ht
    obtain ⟨m',mw,hm'⟩ := (fn0_function_l KN nf).2.2 h' ht'
    have yes := track_response_image Z W e hw code ((read h' m').mp hm').2
    obtain ⟨n,nw,hf⟩ := (TM (e.map h')).mp ht
    have eq := track_response_agrees Z wM (two_track_code_image Z W e code) TM sM uM uM nw hf
      (fun i _ a b ia ib=>uM.1.2 i a b ia ib ▸ fun _=>Iff.rfl) yes reply
    exact eq ▸ (ent h' m' ν).mp hm'

#print axioms two_tracks_image
#print axioms track_prestra_at_image
end UltimateL.RouteCol
