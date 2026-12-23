import UltimateL_WoodinGHPathCount
import UltimateL_WoodinGHPackedLetters

/-! Finite agreement of zipped functions gives simultaneous
agreement of their two components. The outer and inner alphabets
need not be countable. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w n X Y A x y z a b c : M.Domain}

theorem gh_path_product (hx : Hod_d X) (hy : Hod_d Y) (prod : M.IsCartesianProduct J A X Y) :
    Hod_d A := by
  let e := ghHodIncl Z
  obtain ⟨P,pair⟩ := ZF.exists_cartesianProduct W I (⟨X,hx⟩ : H.Domain) (⟨Y,hy⟩ : H.Domain)
  have amb : M.IsCartesianProduct J P.val X Y :=
    image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pair
  have eq := Z.1.eq_of_same_members _ _ fun p => (amb p).trans (prod p).symm
  exact eq ▸ P.property

theorem gh_path_left (xf : Fn0_d w X x) (yf : Fn0_d w Y y) (zip : Td_zip_d x y z) :
    M.IsLeftFunctionProjection J x z w X := by
  refine ⟨fn0_function_l K xf,fun i u => ?_⟩
  constructor
  · intro iu
    obtain ⟨v,_,iv⟩ := yf.2.1 _ (xf.bound_l iu).1
    obtain ⟨p,pair⟩ := J.total u v
    exact ⟨p,v,(zip i p).mpr ⟨u,v,iu,iv,pair⟩,pair⟩
  rintro ⟨p,_,ip,pair⟩
  obtain ⟨s,t,is',_,st⟩ := (zip i p).mp ip
  exact (kpair_injective_l M st pair).1 ▸ is'

theorem gh_path_right (xf : Fn0_d w X x) (yf : Fn0_d w Y y) (zip : Td_zip_d x y z) :
    M.IsRightFunctionProjection J y z w Y := by
  refine ⟨fn0_function_l K yf,fun i v => ?_⟩
  constructor
  · intro iv
    obtain ⟨u,_,iu⟩ := xf.2.1 _ (yf.bound_l iv).1
    obtain ⟨p,pair⟩ := J.total u v
    exact ⟨p,u,(zip i p).mpr ⟨u,v,iu,iv,pair⟩,pair⟩
  rintro ⟨p,_,ip,pair⟩
  obtain ⟨s,t,_,it,st⟩ := (zip i p).mp ip
  exact (kpair_injective_l M st pair).2 ▸ it

include Z in
theorem gh_path_unpair (xf : Fn0_d w X x) (yf : Fn0_d w Y y) (zip : Td_zip_d x y z)
    (af : Fn0_d w X a) (bf : Fn0_d w Y b) (other : Td_zip_d a b c)
    (near : GhNear (M:=M) n z c) : GhNear (M:=M) n x a ∧ GhNear (M:=M) n y b := by
  constructor
  · intro i hi v
    refine ((gh_path_left Z xf yf zip).2 i v).trans (Iff.trans ?_
      ((gh_path_left Z af bf other).2 i v).symm)
    exact exists_congr fun p => exists_congr fun _ => and_congr (near i hi p) Iff.rfl
  intro i hi v
  refine ((gh_path_right Z xf yf zip).2 i v).trans (Iff.trans ?_
    ((gh_path_right Z af bf other).2 i v).symm)
  exact exists_congr fun p => exists_congr fun _ => and_congr (near i hi p) Iff.rfl

theorem gh_path_left_eq (fst : M.IsLeftFunctionProjection J x z w X)
    (snd : M.IsLeftFunctionProjection J a z w X) : x = a := by
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fst.1) (fn0_of_function_l K snd.1)
  intro i iw
  obtain ⟨v,_,iv⟩ := fst.1.2.2 i iw
  exact ⟨v,iv,(snd.2 i v).mpr ((fst.2 i v).mp iv)⟩

#print axioms gh_path_product
#print axioms gh_path_left
#print axioms gh_path_right
#print axioms gh_path_unpair
#print axioms gh_path_left_eq
end UltimateL.Intro.RankMarker
