import UltimateL_WoodinGHPathActual
import UltimateL_WoodinGHThinTree

/-! A pure real-language query on x and a code u. It checks
validity of u and that the decoded parameter and x satisfy the HC
formula. The auxiliary name of x is existentially quantified. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

noncomputable def ghPathQuery : Rt_form_m 4 :=
  .existsR (.conj (kc_rt_rename_m kc_valid_t (fun i => [1,2,0].get i))
    (.conj (kc_rt_rename_m kc_valid_t (fun i => [1,2,4].get i))
      (.conj (kc_rt_rename_m ghPathActual (fun i => [1,2,0,3].get i))
        (kc_rt_rename_m (ghHcCompiled ψ) (fun i => [1,2,0,4].get i)))))

set_option maxHeartbeats 1600000 in
theorem gh_path_query_read :
    GhRTFour (ghPathQuery ψ) z R f g x u ↔
      ∃ a, M.mem a R ∧ Rt_truth_d z R kc_valid_t (fun i => [f,g,a].get i) ∧
        Rt_truth_d z R kc_valid_t (fun i => [f,g,u].get i) ∧ GhRTFour ghPathActual z R f g a x ∧
        GhRTFour (ghHcCompiled ψ) z R f g a u := by
  let v (a : M.Domain) : Fin 5 → M.Domain := Fin.cases a (fun i => [f,g,x,u].get i)
  have triple (a : M.Domain) (i : Fin 5) :
      Rt_truth_d z R (kc_rt_rename_m kc_valid_t (fun k => [1,2,i].get k)) (v a) ↔
        Rt_truth_d z R kc_valid_t (fun k => [f,g,v a i].get k) := by
    refine (kc_rt_rename_truth_l kc_valid_t _ z R (v a)).trans ?_
    exact Iff.of_eq (congrArg (Rt_truth_d z R kc_valid_t)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))
  have four (a : M.Domain) (χ : Rt_form_m 4) (i : Fin 5) :
      Rt_truth_d z R (kc_rt_rename_m χ (fun k => [1,2,0,i].get k)) (v a) ↔
        GhRTFour χ z R f g a (v a i) := by
    refine (kc_rt_rename_truth_l χ _ z R (v a)).trans ?_
    exact Iff.of_eq (congrArg (Rt_truth_d z R χ)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))))
  exact exists_congr fun a => and_congr Iff.rfl
    (and_congr (triple a 0) (and_congr (triple a 4)
      (and_congr (four a ghPathActual 3) (four a (ghHcCompiled ψ) 4))))

include dc real ez zw idx in
set_option maxHeartbeats 2000000 in
theorem gh_path_query (xr : M.mem x R) (ur : M.mem u R) :
    GhRTFour (ghPathQuery ψ) z R f g x u ↔
      ∃ q, Kh_name_d w z f g u q ∧ Kh_counted_d w q ∧
        Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,q].get i) := by
  have re (r) : M.mem r R ↔ Fn0_d w w r :=
    (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have sub : M.MemberSubset z R := fun a az => (ez a az).elim
  refine (gh_path_query_read ψ).trans ?_
  constructor
  · rintro ⟨a,ar,va,vu,hit,test⟩
    obtain ⟨y,_,ny⟩ := kc_valid_name_l Z real.1 dc ez zw re idx ar va
    obtain ⟨q,qh,nq⟩ := kc_valid_name_l Z real.1 dc ez zw re idx ur vu
    have eq := (gh_path_actual Z real ez zw idx xr ny).mp hit
    subst y
    exact ⟨q,nq,qh,(gh_hc_compiled Z dc real ψ sub ez zw idx ny nq).mp test⟩
  rintro ⟨q,nq,_,ok⟩
  obtain ⟨C,H,cover⟩ := (gh_counted_omega_reals Z real.1).2 x ((re x).mp xr)
  obtain ⟨a,D,E,binary,iso⟩ := kc_object_encode_l Z real.1 zw idx cover
  have nx : Kh_name_d w z f g a x := ⟨D,C,E,iso⟩
  refine ⟨a,(re a).mpr binary.1,iso.valid_l Z real.1 ez zw re idx binary.1,?_,
    (gh_path_actual Z real ez zw idx xr nx).mpr rfl,
    (gh_hc_compiled Z dc real ψ sub ez zw idx nx nq).mpr ok⟩
  obtain ⟨_,_,_,iso'⟩ := nq
  exact iso'.valid_l Z real.1 ez zw re idx ((re u).mp ur)

#print axioms gh_path_query_read
#print axioms gh_path_query
end UltimateL.Intro.RankMarker
