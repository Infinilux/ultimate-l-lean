import ColumnVpSteeringBase
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "KN" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l KN

include Z W in
theorem follows_pull {w r σ : N.Domain} (hw : N.IsOmega w) (rf : N.IsSetFunctionFromTo J r w w)
    {b : Bool} (follow : Gm_follows_d I b (e.map w) (e.map σ) (e.map r)) :
    Gm_follows_d J b w σ r := by
  intro n nw turn s rest a na
  have tr := image_restriction_l W Z e.map e.inj e.full rf.1.1 rest
  exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1 s a σ).mpr
    (follow (e.map n) (e.mem.mpr nw) ((full_turn_image Z W e hw nw b).mp turn) (e.map s) tr
      (e.map a) ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1 n a r).mp na))

include Z in
theorem steering_turn_set (w : M.Domain) (b : Bool) :
    ∃A,M.MemberSubset A w∧∀n,M.mem n w→(M.mem n A↔Gm_turn_d I b w n) := by
  cases b with
  | true =>
    obtainₛ A,ar := ⟪n∈w | Gm_even_d(w,n)⟫ using I
    exact ⟨A,fun n na=>((ar n).mp na).1,fun n nw=>(ar n).trans (and_iff_right nw)⟩
  | false =>
    obtainₛ A,ar := ⟪n∈w | ¬Gm_even_d(w,n)⟫ using I
    exact ⟨A,fun n na=>((ar n).mp na).1,fun n nw=>(ar n).trans (and_iff_right nw)⟩

#print axioms follows_pull
end UltimateL.RouteCol
