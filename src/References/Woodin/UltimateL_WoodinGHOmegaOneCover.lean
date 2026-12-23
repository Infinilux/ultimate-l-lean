import UltimateL_WoodinGHCountableOrdinalNorm
import UltimateL_WoodinGHProjectiveBase
import UltimateL_WoodinGHPreorderDerivation
import UltimateL_WoodinHCGuardTrack
import UltimateL_WoodinCodedCut
import UltimateL_QuotientHeight

/-! The first uncountable alphabet. The countable-ordinal code norm is
onto ω₁ in ZF; its comparison is projective independently of the decoder.
Thus all countably complete ultrafilters on finite words over ω₁ admit a
single real catalog under AD + DC. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ z f g κ : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
  (th : Theta J R θ) (hz : ∀ a, ¬ M.mem a z) (zw : M.mem z w)
  (idx : Kc_index_d J w f g) (of' : Od_d f) (og : Od_d g)

private noncomputable def ordinalHC : Kh_form_m 1 :=
  Kh_form_m.of_formula_l (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl)

include real in
private theorem ordinalHC_truth {u : M.Domain} (hu : Kh_counted_d w u) :
    Kh_truth_d z (Kh_counted_d w) ordinalHC (fun _ => u) ↔ M.IsOrdinal u := by
  have wh := (gh_counted_omega_reals Z real.1).1
  exact (kh_delta0_truth_l Z.1 z gh_hc_trans _ _ (KP.ord0_delta_l _) (fun _ => u)
    (fun _ => hu) wh).trans ((KP.ord0_native_sat_l Z.1 ⟨fun _ => u,fun _ => w⟩ .newest).trans
      (KP.ord0_iff_l K))

include real ad dc th hz zw idx of' og in
set_option maxHeartbeats 1800000 in
private theorem projective_named {a : M.Domain → M.Domain} (na : GhRealName (M := M) w a)
    (ψ : Kh_form_m 1) :
    GhPointclass Z w R θ (fun x => ∃ u, Kh_counted_d w u ∧ Kh_name_d w z f g (a x) u ∧
      Kh_truth_d z (Kh_counted_d w) ψ (fun _ => u)) := by
  let v : M.Domain → Fin 3 → M.Domain := fun x i => [f,g,a x].get i
  have names : GhVariables (M := M) w v := Fin.cases (gh_real_constant Z real of' idx.fst)
    (Fin.cases (gh_real_constant Z real og idx.snd) (Fin.cases na (fun i => i.elim0)))
  let p := Rt_form_m.conj kc_valid_t (kc_hc_compile_m ψ 0 1 (fun _ => (2 : Fin 3)))
  apply gh_pc_congr Z (gh_projective_pointclass Z real ad dc th hz p v names)
  intro x xf
  let b := a x
  have bf : Fn0_d w w b := na.2.2 x xf
  have re u : M.mem u R ↔ Fn0_d w w u := (real.2 u).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have read (u : M.Domain) (name : Kh_name_d w z f g b u) :
      Rt_truth_d z R (kc_hc_compile_m ψ 0 1 (fun _ => (2 : Fin 3))) (v x) ↔
      Kh_truth_d z (Kh_counted_d w) ψ (fun _ => u) :=
    kc_hc_compile_truth_l Z real.1 dc hz zw re (fun t h => (hz t h).elim) ψ 0 1
      (fun _ => 2) (v x) (fun _ => u) idx (fun _ => name)
  constructor
  · rintro ⟨ok,pos⟩
    obtain ⟨u,ct,nm⟩ := kc_valid_name_l Z real.1 dc hz zw re idx ((re b).mpr bf) ok
    exact ⟨u,ct,nm,(read u nm).mp pos⟩
  · rintro ⟨u,_,nm,pass⟩
    obtain ⟨_,_,_,iso⟩ := nm
    exact ⟨iso.valid_l Z real.1 hz zw re idx bf,(read u ⟨_,_,_,iso⟩).mpr pass⟩

include real ad dc th hz zw idx of' og in
private theorem projective_ordinal {a : M.Domain → M.Domain} (na : GhRealName (M := M) w a) :
    GhPointclass Z w R θ (fun x => ∃ i, GhOrdName (M := M) w z f g (a x) i) := by
  apply gh_pc_congr Z (projective_named Z real ad dc th hz zw idx of' og na ordinalHC)
  intro x _
  constructor
  · rintro ⟨u,hu,nm,h⟩
    exact ⟨u,(ordinalHC_truth (z := z) Z real hu).mp h,nm⟩
  · rintro ⟨u,o,D,T,F,nm⟩
    obtain ⟨h,cover⟩ := nm.cover_kp_l K
    exact ⟨u,⟨T,h,cover⟩,⟨D,T,F,nm⟩,(ordinalHC_truth (z := z) Z real ⟨T,h,cover⟩).mpr o⟩

include real ad dc th hz zw idx of' og in
private theorem projective_positive {a : M.Domain → M.Domain} (na : GhRealName (M := M) w a) :
    GhPointclass Z w R θ (fun x => ∃ i, GhOrdName (M := M) w z f g (a x) i ∧ ∃ j, M.mem j i) := by
  apply gh_pc_congr Z (projective_named Z real ad dc th hz zw idx of' og na
    (.conj ordinalHC (.existsE (.member 0 1))))
  intro x _
  constructor
  · rintro ⟨u,hu,nm,o,j,_,ji⟩
    exact ⟨u,⟨(ordinalHC_truth (z := z) Z real hu).mp o,nm⟩,j,ji⟩
  · rintro ⟨u,⟨o,D,T,F,nm⟩,j,ji⟩
    obtain ⟨h,cover⟩ := nm.cover_kp_l K
    have hu : Kh_counted_d w u := ⟨T,h,cover⟩
    exact ⟨u,hu,⟨D,T,F,nm⟩,(ordinalHC_truth (z := z) Z real hu).mpr o,j,gh_hc_trans _ hu j ji,ji⟩


set_option maxHeartbeats 2400000 in
include real ad dc th in
theorem gh_omega_one_presented_norm (hart : M.IsHartogsNumber J κ w) :
    GhPresentedNorm Z w R θ κ := by
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  have re u : M.mem u R ↔ Fn0_d w w u := (real.2 u).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  obtain ⟨f,g,_,_,_,_,idx,of',og,_⟩ := kc_basic_validity_od_tree (A := z) Z real.1 dc hart hz zw re
  obtain ⟨F,fn,sur,rd⟩ := gh_countable_ordinal_norm Z real hz zw idx hart
  obtain ⟨l,r,cr,spl⟩ := gh_coordinates_split Z real
  let v : M.Domain → Fin 4 → M.Domain := fun x i => [f,g,l x,r x].get i
  have names : GhVariables (M := M) w v := Fin.cases (gh_real_constant Z real of' idx.fst)
    (Fin.cases (gh_real_constant Z real og idx.snd) (Fin.cases cr.1 (Fin.cases cr.2.1 (fun i => i.elim0))))
  let nam := GhOrdName (M := M) w z f g
  let yes := fun x => ∃ i, nam x i
  let pos := fun x => ∃ i, nam x i ∧ ∃ j, M.mem j i
  have left : GhPointclass Z w R θ (fun t => yes (l t)) :=
    projective_ordinal Z real ad dc th hz zw idx of' og cr.1
  have right : GhPointclass Z w R θ (fun t => yes (r t)) :=
    projective_ordinal Z real ad dc th hz zw idx of' og cr.2.1
  have positive : GhPointclass Z w R θ (fun t => pos (r t)) :=
    projective_positive Z real ad dc th hz zw idx of' og cr.2.1
  have memtest := gh_projective_pointclass Z real ad dc th hz kc_mem_t v names
  have test := gh_pc_or Z real ad dc th
    (gh_pc_and Z real ad dc th left (gh_pc_and Z real ad dc th right memtest))
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th left) positive)
  obtain ⟨Y,pres,val⟩ := test
  refine ⟨F,Y,fn,sur,pres,?_⟩
  intro t tr x xr y yr split
  have tf := (re t).mp tr
  obtain ⟨ex,ey⟩ := gh_split_eq Z real.1 (spl t tf) split
  subst x; subst y
  apply (val t tf).trans
  have mtest {i j} (oi : nam (l t) i) (oj : nam (r t) j) :
      Rt_truth_d z R kc_mem_t (v t) ↔ M.mem i j := by
    obtain ⟨_,_,_,_,a⟩ := oi
    obtain ⟨_,_,_,_,b⟩ := oj
    exact kc_mem_truth_l Z real.1 idx hz zw (fun b => (re b).mpr) a b
  have bound {x j} (xr : M.mem x R) (jn : nam x j) : M.mem j κ :=
    fn.output_mem_of_pairMember ((rd x j).mpr ⟨xr,Or.inl jn⟩)
  constructor
  · rintro (⟨⟨i,hi⟩,⟨j,hj⟩,test'⟩ | ⟨no,j,hj,d,dj⟩)
    · exact ⟨i,bound xr hi,(rd _ _).mpr ⟨xr,Or.inl hi⟩,j,bound yr hj,
        (rd _ _).mpr ⟨yr,Or.inl hj⟩,(mtest hi hj).mp test'⟩
    · have zz : Rd_entry_d (l t) z F := (rd _ _).mpr ⟨xr,Or.inr ⟨rfl,no⟩⟩
      have zi : M.mem z j := by
        rcases KP.ordinal_trichotomy_l K ((real.1.isOrdinal K).mem zw) hj.1 with eq | lt | rev
        · exact (hz d (eq.symm ▸ dj)).elim
        · exact lt
        · exact (hz j rev).elim
      exact ⟨z,fn.output_mem_of_pairMember zz,zz,j,bound yr hj,(rd _ _).mpr ⟨yr,Or.inl hj⟩,zi⟩
  · rintro ⟨i,_,li,j,_,rj,ij⟩
    rcases ((rd _ _).mp rj).2 with hj | ⟨eq,_⟩
    · rcases ((rd _ _).mp li).2 with hi | ⟨_,no⟩
      · exact .inl ⟨⟨i,hi⟩,⟨j,hj⟩,(mtest hi hj).mpr ij⟩
      · exact .inr ⟨no,j,hj,i,ij⟩
    · exact (hz i (eq ▸ ij)).elim

include real ad dc th in
theorem gh_omega_one_measure_cover (hart : M.IsHartogsNumber J κ w) :
    GhMeasureCover Z w R κ := by
  have norm := gh_omega_one_presented_norm Z real ad dc th hart
  have norm₀ := norm
  obtain ⟨F,_,fn,sur,_⟩ := norm₀
  have kt := surjection_below_theta Z th hart.1 fn sur
  have sk := UltimateL.CoveringInternal.hartogs_omega Z real.1 hart
  have inf : M.IsInfiniteCardinal J w κ := ⟨sk.1,ZF.exists_inclusionInjection Z J (sk.1.1.transitive.memberSubset sk.2.1)⟩
  exact gh_incidence_cover Z real ad dc th kt (gh_matrix_of_preorder Z real ad dc th inf norm)

include real ad dc th in
theorem gh_omega_one_tree {Q H T A : M.Domain} (hart : M.IsHartogsNumber J κ w)
    (pair : M.IsCartesianProduct J Q w κ) (space : Fseq_space_d J w Q H)
    (tree : Tree_d H T) (sub : M.MemberSubset A R)
    (test : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x A)) :
    GhPresented Z w R θ A ∧ GhRawHom Z w θ A := by
  obtain ⟨F,_,fn,sur,_⟩ := gh_omega_one_presented_norm Z real ad dc th hart
  have kt := surjection_below_theta Z th hart.1 fn sur
  have yes := gh_wilson_tree Z dc real ad th kt pair space (gh_omega_one_measure_cover Z real ad dc th hart) sub tree test
  exact ⟨yes,gh_denormalize Z real ad dc th yes⟩

#print axioms gh_omega_one_tree
#print axioms gh_omega_one_presented_norm
#print axioms gh_omega_one_measure_cover
end UltimateL.Intro.RankMarker
