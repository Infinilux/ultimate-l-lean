import UltimateL_WoodinGHCountableRootDecoder
import UltimateL_WoodinGHRelativeProjective
import UltimateL_WoodinGHRowReal
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

/-! Arbitrary real parameters may be pinned by a closed equality test.
Consequently *each* fiber of a single internal partial decoding of all
ordinals below Hartogs(ω) is presented. No simultaneous selection of
names or presentations is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th in
theorem gh_pc_pin_real {l r : M.Domain → M.Domain} {a : M.Domain}
    (co : GhCoordinates (M:=M) w l r) (ar : M.mem a R) (body : M.Domain → M.Domain → Prop)
    (pc : GhPointclass Z w R θ (fun x => body (l x) (r x))) :
    GhPointclass Z w R θ (fun x => body x a) := by
  have q := gh_pc_const Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) co.2.1 a
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun x y => y=a ∧ body x y)
    (gh_pc_and Z real ad dc th q pc))
  exact fun x _ => ⟨fun ⟨y,_,e,p⟩ => e ▸ p,fun h => ⟨a,ar,rfl,h⟩⟩

include real ad dc th in
theorem gh_pc_pin_three {a b c : M.Domain} (ar : M.mem a R) (br : M.mem b R)
    (cr : M.mem c R) (body : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (pc : ∀ {u v p q}, GhRealName (M:=M) w u → GhRealName (M:=M) w v →
      GhRealName (M:=M) w p → GhRealName (M:=M) w q →
      GhPointclass Z w R θ (fun x => body (u x) (v x) (p x) (q x))) :
    GhPointclass Z w R θ (fun x => body x a b c) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_pin_real Z real ad dc th co ar (fun x y => body x y b c)
  apply gh_pc_pin_real Z real ad dc th co br (fun x y => body (l x) (r x) y c)
  apply gh_pc_pin_real Z real ad dc th co cr (fun x y => body (l (l x)) (r (l x)) (r x) y)
  exact pc (gh_real_comp Z real co.1 (gh_real_comp Z real co.1 co.1))
    (gh_real_comp Z real co.2.1 (gh_real_comp Z real co.1 co.1)) (gh_real_comp Z real co.2.1 co.1) co.2.1

set_predicate GhHcLeaf / ghHcLeaf_m (w z f g p a) in M :=
  ⟪∃ D T H, kc_iso_sat_l(w,z,f,g,p,D,T,H,a)⟫

include real idx in
theorem gh_hc_leaf_unique {a b p : M.Domain}
    (ez : ∀ y, ¬ M.mem y z) (zw : M.mem z w)
    (u : GhHcLeaf (M:=M) w z f g p a) (v : GhHcLeaf (M:=M) w z f g p b) : a=b := by
  obtain ⟨_,_,_,s⟩ := u
  obtain ⟨_,_,_,t⟩ := v
  have re (r) (h : Fn0_d w w r) := (real.2 r).mpr (fn0_function_l K h)
  exact (kc_eq_truth_l (A:=z) Z real.1 idx ez zw re s t).mp
    ((kc_eq_truth_l (A:=z) Z real.1 idx ez zw re s s).mpr rfl)

include real idx in
theorem gh_hc_leaf_onto {a : M.Domain} (zw : M.mem z w) (hΩ : M.IsHartogsNumber J Ω w)
    (ao : M.mem a Ω) : ∃ p, M.mem p R ∧ GhHcLeaf (M:=M) w z f g p a := by
  obtain ⟨b,bo,ab⟩ := (co_hartogs_omega_limit_l K real.1 hΩ).2.2 a ao
  obtain ⟨H,fn,inj⟩ := (hΩ.2 b (hΩ.1.mem bo)).mp bo
  have cover : Kc_cover_d w b H a := by
    refine ⟨(hΩ.1.mem bo).transitive,ab,fn0_of_function_l K fn,?_⟩
    intro x _ y _ i _ xi yi
    exact inj x y i xi yi
  obtain ⟨p,D,G,bin,iso⟩ := kc_object_encode_l Z real.1 zw idx cover
  exact ⟨p,(real.2 _).mpr (fn0_function_l K bin.1),D,b,G,iso⟩

include real ad dc th idx in
set_option maxHeartbeats 1800000 in
theorem gh_hc_ordinal_fiber {a : M.Domain} (ez : ∀ y, ¬ M.mem y z) (zw : M.mem z w)
    (hΩ : M.IsHartogsNumber J Ω w) (ao : M.mem a Ω) :
    GhPointclass Z w R θ (fun p => GhHcLeaf (M:=M) w z f g p a) := by
  obtain ⟨c,cr,D,T,H,cx⟩ := gh_hc_leaf_onto Z real idx zw hΩ ao
  have fr := (real.2 _).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 _).mpr (fn0_function_l K idx.snd)
  let body (p i j t : M.Domain) :=
    Rt_truth_d z R kc_valid_t (fun k => [i,j,p].get k) ∧
      Rt_truth_d z R kc_eq_t (fun k => [i,j,p,t].get k)
  have pc {u v h q} (un : GhRealName (M:=M) w u) (vn : GhRealName (M:=M) w v)
      (hn : GhRealName (M:=M) w h) (qn : GhRealName (M:=M) w q) :
      GhPointclass Z w R θ (fun x => body (u x) (v x) (h x) (q x)) := by
    apply gh_pc_and Z real ad dc th
    · refine gh_projective_pointclass Z real ad dc th ez kc_valid_t (fun x k => [v x,h x,u x].get k) ?_
      exact Fin.cases vn (Fin.cases hn (Fin.cases un (fun i => i.elim0)))
    · refine gh_projective_pointclass Z real ad dc th ez kc_eq_t (fun x k => [v x,h x,u x,q x].get k) ?_
      exact Fin.cases vn (Fin.cases hn (Fin.cases un (Fin.cases qn (fun i => i.elim0))))
  have re r : M.mem r R ↔ Fn0_d w w r :=
    (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  apply gh_pc_congr Z (gh_pc_pin_three Z real ad dc th fr gr cr body @pc)
  intro p pf
  constructor
  · rintro ⟨valid,same⟩
    obtain ⟨y,_,D',T',H',c'⟩ := kc_valid_name_l Z real.1 dc ez zw re idx ((re p).mpr pf) valid
    have eq := (kc_eq_truth_l Z real.1 idx ez zw (fun r => (re r).mpr) c' cx).mp same
    exact ⟨D',T',H',eq ▸ c'⟩
  · rintro ⟨D',T',H',c'⟩
    exact ⟨c'.valid_l Z real.1 ez zw re idx pf,
      (kc_eq_truth_l Z real.1 idx ez zw (fun r => (re r).mpr) c' cx).mpr rfl⟩

#print axioms gh_hc_leaf_onto
#print axioms gh_hc_leaf_unique
#print axioms gh_hc_ordinal_fiber
end UltimateL.Intro.RankMarker
