import UltimateL_WoodinGHOrdinalNestedDrift
import UltimateL_WoodinGHEchoRead
import UltimateL_WoodinGHEchoImage

/-! Pack an output and its literal OD-real pool into the fixed target
of a coherent two-challenge trial. The packed target is HC, not
necessarily a real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCountedOdPool / ghCountedOdPool_m (D) in M using J :=
  ⟪∃ w, omega0_sat_l(w) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,w) ∧
    ∀ z, z ∈ D ↔ Fn0_d(w,w,z) ∧ Od_d(z)⟫

def ghPairEnv {N : Structure.{0}} (i y : N.Domain) : Env N 2 :=
  ⟨Fin.cases y (fun _ => i),fun _ => i⟩

noncomputable def ghPoolStamp : Formula 1 2 :=
  .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (.conj (.mem (.bound 1) .newest) (.conj ((ghCountedOdPool_m (.newest : Term 1)).rename (fun _ => 0))
      (ghOrdinalOnly.rename (Fin.cases 1 (fun _ => 3)))))))

theorem gh_pool_stamp_closed : ghPoolStamp.FreeClosed := by
  exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename ..).mpr (ghCountedOdPool_m_freeClosed _ rfl),
    (Definitional.Formula.freeClosed_rename ..).mpr gh_ordinal_only_closed⟩

theorem gh_pool_stamp_read {N : Structure.{0}} (e : Extensional N) (i p : N.Domain) :
    Formula.satisfies (ghPairEnv i p) ghPoolStamp ↔ ∃ y D,
      KPair_d N p y D ∧ N.mem y D ∧
      Formula.satisfies (⟨fun _ => D,fun _ => i⟩ : Env N 1) (ghCountedOdPool_m .newest) ∧
      Formula.satisfies (ghPairEnv i y) ghOrdinalOnly := by
  simp only [ghPoolStamp,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l e, Formula.satisfies_mem_iff,Formula.satisfies_rename]
  apply exists_congr; intro y; apply exists_congr; intro D
  have eq : Env.reindex (((ghPairEnv i p).push y).push D) (Fin.cases 1 (fun _ => 3)) =
      ghPairEnv i y := by
    change (⟨_,_⟩ : Env N 2) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,fun _ => i⟩ : Env N 2))
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  rw [eq]
  have ed : Env.reindex (((ghPairEnv i p).push y).push D) (fun _ : Fin 1 => 0) =
      (⟨fun _ => D,fun _ => i⟩ : Env N 1) := rfl
  rw [ed]
  rfl

noncomputable def ghPoolEchoTest : Formula 1 2 :=
  .existsE (.existsE (.conj (kpair0_m .newest (.bound 2) (.bound 1))
    ((ghEchoTest ghPoolStamp true).rename (Fin.cases 0 (fun _ => 3)))))

theorem gh_pool_echo_test_closed : ghPoolEchoTest.FreeClosed :=
  ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_test_closed _ gh_pool_stamp_closed true)⟩

variable {w R H y i : M.Domain}
include Z in
set_option maxHeartbeats 2600000 in
theorem gh_pool_echo_test_read (real : Baire_d J w R) (dc : Dc_d J w)
    (space : ∀ z, M.mem z H ↔ Kh_counted_d w z) (e : M.Domain)
    (yh : Kh_counted_d w y) (ih : Kh_counted_d w i) :
    Kh_truth_d e (Kh_counted_d w) (Kh_form_m.of_formula_l ghPoolEchoTest gh_pool_echo_test_closed)
      (fun j => [y,i].get j) ↔ ∃ D p, Kh_counted_d w D ∧ Kh_counted_d w p ∧
        KPair_d M p y D ∧ GhEchoTrial Z ghPoolStamp true w p i := by
  let ne : Nonempty {z // M.mem z H} := ⟨⟨y,(space _).mpr yh⟩⟩
  let N := rt_model_l H ne
  let cx : N.Domain := ⟨y,(space _).mpr yh⟩
  let ci : N.Domain := ⟨i,(space _).mpr ih⟩
  let η := ghPairEnv ci cx
  have eq : (fun j => (η.bound j).val) = (fun j => [y,i].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  refine (Iff.of_eq (congrArg (Kh_truth_d e (Kh_counted_d w)
    (Kh_form_m.of_formula_l ghPoolEchoTest gh_pool_echo_test_closed)) eq.symm)).trans
      ((gh_hc_space_formula Z (R:=e) space ne _ gh_pool_echo_test_closed η).trans ?_)
  simp only [ghPoolEchoTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  have pair (D p : N.Domain) :
      Formula.satisfies ((η.push D).push p) (kpair0_m .newest (.bound 2) (.bound 1)) ↔
        KPair_d M p.val y D.val :=
    (rt_model_delta_l (gh_hc_space_transitive space) ne (kpair0_delta_l ..) _).trans
      (kpair0_sat_l Z.1 _ _ _ _)
  have test (D p : N.Domain) := gh_echo_test_read Z dc ghPoolStamp gh_pool_stamp_closed true real space ne
    (Env.reindex ((η.push D).push p) (Fin.cases 0 (fun _ => 3)))
  constructor
  · rintro ⟨D,p,k,h⟩
    exact ⟨D.val,p.val,(space _).mp D.property,(space _).mp p.property,(pair D p).mp k,(test D p).mp h⟩
  rintro ⟨D,p,dh,ph,k,h⟩
  let d : N.Domain := ⟨D,(space _).mpr dh⟩
  let t : N.Domain := ⟨p,(space _).mpr ph⟩
  exact ⟨d,t,(pair d t).mpr k,(test d t).mpr h⟩

#print axioms gh_pool_echo_test_read
end UltimateL.Intro.RankMarker
