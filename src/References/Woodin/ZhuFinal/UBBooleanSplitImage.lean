import UBBooleanRankImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
theorem bool_split_up (e : FullMap N M) {w R z x y : N.Domain} {Rbig : M.Domain}
    (real : Baire_d J w R) (upper : Baire_d I (e.map w) Rbig)
    (realImg : ∀ x, N.mem x R → M.mem (e.map x) Rbig)
    (zr : N.mem z R) (xr : N.mem x R) (yr : N.mem y R) (split : GhSplit W w z x y) :
    GhSplit Z (e.map w) (e.map z) (e.map x) (e.map y) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have clock : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  have up : GhDigits Z (e.map w) (e.map l) (e.map h) := by
    refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.1,
      image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.2.1,?_,?_⟩
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.1.1.1 i n).mp ent
      exact image_nat_add_l W Z e.map e.inj e.full real.1 (clock.1.input_mem_of_pairMember jv) (cl.left_read _ _ jv)
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.2.1.1.1 i n).mp ent
      obtain ⟨k,kw,add,succ⟩ := cl.right_read _ _ jv
      exact ⟨e.map k,e.mem.mpr kw,image_nat_add_l W Z e.map e.inj e.full real.1 (clock.2.1.input_mem_of_pairMember jv) add,
        image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 succ⟩
  have native := (gh_fixed_split W real clock zr xr yr).mpr split
  let ρ : Env N 6 := ⟨fun j => [w,l,h,z,x,y].get j,fun _ => z⟩
  have upread : GhFixedSplit (e.map w) (e.map l) (e.map h) (e.map z) (e.map x) (e.map y) := by
    apply (ghFixedSplit_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    apply (delta0_image_l e.map e.inj e.full (ghFixedSplit_delta ..) ρ).mp
    exact (ghFixedSplit_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr native
  exact (gh_fixed_split Z upper up (realImg z zr) (realImg x xr) (realImg y yr)).mp upread


include W in
theorem bool_split_decode {w R y : N.Domain} (real : Baire_d J w R) (yr : N.mem y R) :
    ∃ u v, N.mem u R ∧ N.mem v R ∧ GhSplit W w y u v := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have digits : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  obtain ⟨u,v,dec⟩ := split_decode_exists W (fn0_of_function_l (ZF.modelsKP W) digits.1)
    (fn0_of_function_l (ZF.modelsKP W) digits.2.1) (fn0_of_function_l (ZF.modelsKP W) ((real.2 y).mp yr))
  have ur := (real.2 u).mpr (fn0_function_l (ZF.modelsKP W) dec.2.1)
  have vr := (real.2 v).mpr (fn0_function_l (ZF.modelsKP W) dec.2.2.1)
  exact ⟨u,v,ur,vr,(gh_fixed_split W real digits yr ur vr).mp dec.2.2.2⟩
#print axioms bool_split_up
#print axioms bool_split_decode
end UltimateL.HODSeat.UBScaleSource
