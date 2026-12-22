import UltimateL_WoodinGHWordSlots
import UltimateL_WoodinGHConeParameters

/-! Code a pair consisting of a digit and an ordinal by a single
ordinal below Θ. Decoding works at limit branches as well. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω P Q H T I F C R θ J₀ B e D G U u n s t v q : M.Domain}
  (hw : M.IsOmega ω) (pair : M.IsCartesianProduct J Q ω P)
  (space : Fseq_space_d J ω Q H) (tree : Tree_d H T)
  (inj : M.IsSetInjectionFromTo J e Q B)
  (prod : M.IsCartesianProduct J D ω B) (words : Fseq_space_d J ω D G)

include pair in
theorem gh_packed_letters (real : Baire_d J ω R) (th : Theta J R θ) (pt : M.mem P θ) :
    ∃ B e, M.mem B θ ∧ Od_d e ∧ M.IsSetInjectionFromTo J e Q B := by
  let i := ghHodIncl Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let I' := kp_pair_l (ZF.modelsKP W)
  obtain ⟨w,ow⟩ := ZF.exists_omega W
  have same : i.map w = ω := (image_omega_kp_l i.map i.inj i.full W K ow).eq_l Z.1 real.1
  obtain ⟨ν,_,_,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive ν vt ω wv
  let p : (hod_model_l Z).Domain := ⟨P,hod_ordinal_l Z (th.1.mem pt)⟩
  let a : (hod_model_l Z).Domain := ⟨θ,hod_ordinal_l Z th.1⟩
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) K i.map i.inj i.full (a := a)).mpr th.1
  have wa : (hod_model_l Z).mem w a := (image_member_l i.map i.inj i.full).mp (same.symm ▸ wt)
  obtain ⟨k,kt,inf,pk,wk⟩ := ZF.common_cardinal_l I' W oa wa
    (show (hod_model_l Z).mem p a from pt) wa
  obtain ⟨Y,y⟩ := ZF.exists_cartesianProduct W I' w p
  obtain ⟨g,gi⟩ := ZF.infinite_product_l I' W ow inf wk pk y
  have yp : M.IsCartesianProduct J (i.map Y) (i.map w) P := image_product_l i.map i.inj i.full y
  rw [same] at yp
  have eq := Z.1.eq_of_same_members _ _ fun x => (yp x).trans (pair x).symm
  refine ⟨k.val,g.val,kt,hod_od_l g.property,?_⟩
  rw [← eq]
  exact image_injection_l i.map i.inj i.full gi

include pair in
theorem gh_unpack (qf : Fn0_d n Q q) :
    ∃ t v, Fn0_d n ω t ∧ Fn0_d n P v ∧ Td_zip_d t v q := by
  obtain ⟨d,g,fd,fg,h⟩ := cl_pair_maps_l Z pair
  have fq := fn0_function_l K qf
  obtain ⟨x,fx,tx⟩ := ZF.fseq_compose_l J Z fd fq
  obtain ⟨y,fy,ty⟩ := ZF.fseq_compose_l J Z fg fq
  exact ⟨x,y,fn0_of_function_l K fx,fn0_of_function_l K fy,td_zip_of_recode_l Z pair fd fg h fq tx ty⟩

include hw inj in
theorem gh_packed_limit (uf : Fn0_d ω B u)
    (hit : ∀ n, M.mem n ω → ∃ q r, Fn0_d n Q q ∧ Fseq_recode_d J e q r ∧ M.MemberSubset r u) :
    ∃ q, Fn0_d ω Q q ∧ Fseq_recode_d J e q u := by
  obtainₛ (point) q,qf,h := ⟪i ∈ ω ↦ a ∈ Q | ∃ b, rd_entry0_sat_l(i,b,u) ∧ rd_entry0_sat_l(a,b,e)⟫ using J
  case value =>
    intro i iw
    obtain ⟨n,suc,nw⟩ := hw.1.2 i iw
    obtain ⟨v,r,vf,c,ru⟩ := hit n nw
    obtain ⟨a,aq,ia⟩ := vf.2.1 i suc.predecessor_mem
    obtain ⟨b,_,ab⟩ := inj.1.2.2 a aq
    obtain ⟨d,db,dr⟩ := (c.2 i b).mpr ⟨a,ia,ab⟩
    have ib : Rd_entry_d i b u := ⟨d,db,ru d dr⟩
    refine ⟨a,aq,⟨b,ib,ab⟩,?_⟩
    rintro x ⟨y,iy,xy⟩
    obtain rfl := (fn0_function_l K uf).1.2 i b y ib iy
    exact inj.2 a x b ab xy
  refine ⟨q,fn0_of_function_l K qf,(fn0_function_l K uf).1.1,fun i b => ⟨?_,?_⟩⟩
  · intro ib
    obtain ⟨a,_,ia⟩ := qf.2.2 i (uf.bound_l ib).1
    obtain ⟨_,y,iy,ay⟩ := (h i a).mp ia
    obtain rfl := (fn0_function_l K uf).1.2 i b y ib iy
    exact ⟨a,ia,ay⟩
  · rintro ⟨a,ia,ab⟩
    obtain ⟨_,y,iy,ay⟩ := (h i a).mp ia
    exact inj.1.1.2 a y b ay ab ▸ iy

#print axioms gh_packed_letters
#print axioms gh_unpack
#print axioms gh_packed_limit
end UltimateL.Intro.RankMarker
