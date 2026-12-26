import UltimateL_WoodinGHCriticalStage

/-! Use a single countable ordinal to synchronize the collapsed code and the critical ordinal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable (ne : Nonempty {z // M.mem z H})
local_alias "N₀" => rt_model_l H ne

def ghCriticalArgs (i : Fin 3) : Fin 4 := [2,1,0].get i

noncomputable def ghCriticalTest : Formula 1 2 :=
  .existsE (.existsE (.conj
    (oc_pair_m (𝒞 := kpair_convention_l) (.bound 1) .newest (.bound 3))
    ((ghCriticalStage φ).rename ghCriticalArgs)))

include cl in
theorem gh_critical_test_closed : (ghCriticalTest φ).FreeClosed := by
  exact ⟨oc_pair_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_critical_stage_closed φ cl)⟩

include dc real hc cl in
set_option maxHeartbeats 3700000 in
theorem gh_critical_test_read (η : Env N₀ 2)
    (pair : GhPairCert J H r κ (η.bound 1).val) :
    Formula.satisfies η (ghCriticalTest φ) ↔
      ∃ a B, GhMovingAt Z φ w (η.bound 0).val r a B ∧ GhCriticalFirst Z B w κ := by
  have tr := gh_hc_space_transitive hc
  have rd := gh_hc_space_closed Z dc real hc
  let I := rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)
  have code (i j : N₀.Domain) :
      Formula.satisfies ((η.push i).push j)
        (oc_pair_m (𝒞 := kpair_convention_l) (.bound 1) .newest (.bound 3)) ↔
      GhPairCert J H i.val j.val (η.bound 1).val :=
    (oc_pair_sat_l I (rt_model_ext_l Z.1 tr ne) ((η.push i).push j) (.bound 1) .newest (.bound 3)).trans
      (gh_pair_cert_read Z tr ne rd i j (η.bound 1))
  have read (i j : N₀.Domain) (oj : M.IsOrdinal j.val) :=
    gh_critical_stage_read Z dc real hc φ cl ne (Env.reindex ((η.push i).push j) ghCriticalArgs) oj
  have pr := gh_pair_cert_ambient Z pair
  simp only [ghCriticalTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_rename]
  constructor
  · rintro ⟨i,j,hit,yes⟩
    have pj := gh_pair_cert_ambient Z ((code i j).mp hit)
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pr pj
    exact (read i j (oc_pair_types_l J Z pj).2.1).mp yes
  intro yes
  let i : N₀.Domain := ⟨r,pair.1⟩
  let j : N₀.Domain := ⟨κ,pair.2.1⟩
  exact ⟨i,j,(code i j).mpr pair,(read i j (oc_pair_types_l J Z pr).2.1).mpr yes⟩

include cl dc real hc in
set_option maxHeartbeats 2000000 in
theorem gh_critical_read_hc (e : M.Domain) (yr : M.mem y R)
    (pair : GhPairCert J H r κ c) :
    Kh_truth_d e (Kh_counted_d w) (Kh_form_m.of_formula_l (ghCriticalTest φ)
      (gh_critical_test_closed φ cl)) (fun i => [y,c].get i) ↔ ∃ a B, GhMovingAt Z φ w y r a B ∧ GhCriticalFirst Z B w κ := by
  have yh := gh_hc_space_reals Z real hc y yr
  let n : Nonempty {z // M.mem z H} := ⟨⟨y,yh⟩⟩
  let L := rt_model_l H n
  let u : L.Domain := ⟨y,yh⟩
  let d : L.Domain := ⟨c,pair.2.2.1⟩
  let η : Env L 2 := ⟨Fin.cases u (fun _ => d),fun _ => d⟩
  have same : (fun i => (η.bound i).val) = (fun i => [y,c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have read := (gh_hc_space_formula Z (R:=e) hc n _ (gh_critical_test_closed φ cl) η).trans
    (gh_critical_test_read Z dc real hc φ cl n η pair)
  rw [same] at read
  exact read

#print axioms gh_critical_test_closed
#print axioms gh_critical_test_read
#print axioms gh_critical_read_hc
end UltimateL.Intro.RankMarker
