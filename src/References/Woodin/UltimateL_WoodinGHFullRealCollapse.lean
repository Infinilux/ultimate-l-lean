import UltimateL_WoodinGHRealHCRoot
import UltimateL_WoodinDerivedHCSameReals
import YesMetaZFC.Model.SetTheory.Images.RelationCodeImage

/-! Code recovery in the actual full-real inner model. Use choice only in
the outer ZFC ambient to certify a numeric relation. Reflect
wellfoundedness to the original relation, and do its genuine collapse in
the ZF inner model, rather than assuming dependent choice there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {M V : Structure.{0}} (Z : M.Models ZF) (C : V.Models ZFC)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "D" => ZFC.models_zf_l C
variable (e : FullMap M V)
variable {ω z R E f g : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R))
    (idx : Kc_index_d J ω f g) (hz : ∀ a, ¬ M.mem a z) (zw : M.mem z ω)

set_option maxHeartbeats 1100000 in
include real full idx hz zw in
theorem gh_valid_name_full_reals {b : M.Domain} (br : M.mem b R)
    (valid : Rt_truth_d E R kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ y, Kh_counted_d ω y ∧ Kh_name_d ω z f g b y := by
  have upIdx := idx.image_l Z D e.map e.inj e.full real.1
  have empty a : ¬ V.mem a (e.map z) := by
    intro h
    obtain ⟨x,xz,_⟩ := (e.full z a).mp h
    exact hz x xz
  have realV a : V.mem a (e.map R) ↔ Fn0_d (e.map ω) (e.map ω) a :=
    (full.2 a).trans ⟨fn0_of_function_l (ZF.modelsKP D),fn0_function_l (ZF.modelsKP D)⟩
  have vr : e.map ∘ (fun i : Fin 3 => [f,g,b].get i) = fun i => [e.map f,e.map g,e.map b].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have vv := (rt_truth_of_full_real_set e (A:=E) (R:=R) kc_valid_t (fun i => [f,g,b].get i)).mp valid
  rw [vr] at vv
  obtain ⟨D',R',Y',F',x',sub',read',val',_,_,_,_⟩ :=
    kc_collapse_l D full.1 (ZFC.dc_l (pairs C) C full.1) empty (e.mem.mpr zw) realV upIdx
      ((realV _).mp (e.mem.mpr br)) vv
  obtain ⟨Q,S,_,subQ,readQ⟩ :=
    kc_relation_decode_l Z real.1 idx (fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br))
  have bit i j : Kc_bit_d f g b i j ↔ Kc_bit_d (e.map f) (e.map g) (e.map b) (e.map i) (e.map j) := by
    let ρ : Env M 5 := ⟨fun k => [f,g,b,i,j].get k,fun _ => ω⟩
    exact (kc_bit_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e.map e.inj e.full (kc_bit_delta_l ..) ρ).trans
        (kc_bit_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  have ed i j : Kc_edge_d f g b i j ↔ Kc_edge_d (e.map f) (e.map g) (e.map b) (e.map i) (e.map j) := by
    let ρ : Env M 5 := ⟨fun k => [f,g,b,i,j].get k,fun _ => ω⟩
    exact (kc_edge_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e.map e.inj e.full (kc_edge_delta_l ..) ρ).trans
        (kc_edge_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  have dom (a : M.Domain) : M.mem a Q ↔ V.mem (e.map a) D' :=
    (readQ.carrier a).trans ((bit a a).trans (read'.carrier _).symm)
  have domFull (a : V.Domain) : V.mem a D' ↔ ∃ i, M.mem i Q ∧ e.map i = a := by
    constructor
    · intro aD
      obtain ⟨i,_,rfl⟩ := (e.full ω a).mp (sub' a aD)
      exact ⟨i,(dom i).mpr aD,rfl⟩
    · rintro ⟨i,iQ,rfl⟩
      exact (dom i).mp iQ
  have rel i j : Rd_entry_d i j S ↔ Rd_entry_d (e.map i) (e.map j) R' :=
    (readQ.edges i j).trans ((ed i j).trans (read'.edges _ _).symm)
  have wf : Wf_rel_d Q S := by
    intro A aq
    rintro ⟨a,aa⟩
    have up : V.MemberSubset (e.map A) D' := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (e.full A y).mp hy
      exact (dom x).mp (aq x hx)
    obtain ⟨y,yA,least⟩ := val'.wf (e.map A) up ⟨e.map a,e.mem.mpr aa⟩
    obtain ⟨x,xA,rfl⟩ := (e.full A y).mp yA
    exact ⟨x,xA,fun j jA jx => least (e.map j) (e.mem.mpr jA) ((rel j x).mp jx)⟩
  have ext : Wc_ext_d Q S := by
    intro i iq j jq agr
    apply e.inj
    apply val'.ext (e.map i) ((dom i).mp iq) (e.map j) ((dom j).mp jq)
    intro y yd
    obtain ⟨a,aq,rfl⟩ := (domFull y).mp yd
    exact (rel a i).symm.trans ((agr a aq).trans (rel a j))
  obtain ⟨T,F,iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf ext
  have zq := (dom z).mpr val'.root
  obtain ⟨x,_,root⟩ := iso.function.2.1 z zq
  have cert : Kc_iso_d ω z f g b Q T F x :=
    ⟨subQ,fun i _ => readQ.carrier i,zq,iso.transitive,iso.function,iso.onto,iso.injective,
      root,fun i iq j jq a at' c ct ia jc =>
        (readQ.edges i j).symm.trans (iso.member i iq j jq a at' c ct ia jc)⟩
  exact ⟨x,⟨T,cert.cover_kp_l (ZF.modelsKP Z)⟩,Q,T,F,cert⟩

#print axioms gh_valid_name_full_reals
end UltimateL.Intro.RankMarker
