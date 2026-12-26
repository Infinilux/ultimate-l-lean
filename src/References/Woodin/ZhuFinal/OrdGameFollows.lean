import OrdGameCarrier
import YesMetaZFC.Model.SetTheory.Images.GameCanonicalImage
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


include Z W in
theorem entry_image (a b f : N.Domain) :
    Rd_entry_d (M:=N) a b f ↔ Rd_entry_d (M:=M) (e.map a) (e.map b) (e.map f) := by
  let ι : Env N 3 := ⟨fun i=>[a,b,f].get i,fun _=>a⟩
  exact (rd_entry0_sat_l W.1 ι (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (rd_entry0_delta_l ..) ι).trans (rd_entry0_sat_l Z.1 (image_env_l e.map ι) ..))

theorem real_turn_image (b : Bool) {w n : N.Domain} (hw : N.IsOmega w) (nw : N.mem n w) :
    Gm_turn_d I b w n ↔ Gm_turn_d J b (e.map w) (e.map n) := by
  obtainₛ V,read := ⟪k ∈ w | gm_even_sat_l(w,k)⟫ using I
  have par := (gs_parity_iff_l W hw).mpr (fun k hk=>(read k).trans (and_iff_right hk))
  let η : Env N 2 := ⟨fun i=>[w,V].get i,fun _=>w⟩
  have vpar := (gs_parity_sat_l W.1 η (.bound 0) (.bound 1)).mpr par
  have up := (delta0_image_l e.map e.inj e.full (gs_parity_delta_l (.bound 0) (.bound 1)) η).mp vpar
  have p' : Gs_parity_d (e.map w) (e.map V) := (gs_parity_sat_l Z.1 (image_env_l e.map η) (.bound 0) (.bound 1)).mp up
  have ow := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have even := ((gs_parity_iff_l W hw).mp par n nw).symm.trans
    (e.mem.symm.trans ((gs_parity_iff_l Z ow).mp p' (e.map n) (e.mem.mpr nw)))
  cases b
  · exact not_congr even
  · exact even

theorem actual_follows_absolute (b : Bool) {w γ σ r : N.Domain} (hw : N.IsOmega w) (fn : Fn0_d w γ r) :
    Gm_follows_d I b w σ r ↔ Gm_follows_d J b (e.map w) (e.map σ) (e.map r) := by
  have rr := fn0_function_l (ZF.modelsKP W) fn
  constructor
  · intro localYes k kw own s cut a value
    obtain ⟨n,nw,rfl⟩ := (e.full w k).mp kw
    obtain ⟨u,h⟩ := res0_exists_l (ZF.modelsKP W) r n γ
    have cu := res0_restriction_l (ZF.modelsKP W) fn h
    have ie := image_restriction_l W Z e.map e.inj e.full rr.1.1 cu
    obtain rfl := cut.eq Z.1 ie
    have ev := (rq_fn_image_l W Z e.map e.inj e.full w γ r).mp fn
    obtain ⟨a',_,rfl⟩ := (e.full γ a).mp (ev.bound_l value).2
    have inv := (entry_image Z W e n a' r).mpr value
    exact (entry_image Z W e u a' σ).mp
      (localYes n nw ((real_turn_image Z W e b hw nw).mpr own) u cu a' inv)
  · intro upper n nw own s cut a entry
    apply (entry_image Z W e s a σ).mpr
    exact upper (e.map n) (e.mem.mpr nw) ((real_turn_image Z W e b hw nw).mp own) (e.map s)
      (image_restriction_l W Z e.map e.inj e.full rr.1.1 cut) (e.map a)
      ((entry_image Z W e n a r).mp entry)

#print axioms real_turn_image
#print axioms actual_follows_absolute
end UltimateL.RouteOrdGame
