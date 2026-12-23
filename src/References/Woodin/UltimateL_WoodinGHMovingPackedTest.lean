import UltimateL_WoodinGHMovingPinnedTest
import UltimateL_WoodinGHHCOrdinalPair

/-! Two canonical native ordinal pairs pack r, the challenge d, and its
image s as one HC ordinal parameter. All three are recovered uniquely. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R H r d s z index e x : M.Domain}
private def packSlots (i : Fin 4) : Fin 6 := [4,3,2,1].get i

noncomputable def ghMovingPackedTest (φ : Formula 1 2) : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (oc_pair_m (𝒞:=kpair_convention_l) (.bound 3) (.bound 2) .newest)
      (.conj (oc_pair_m (𝒞:=kpair_convention_l) .newest (.bound 1) (.bound 5))
        ((ghMovingPinnedTest φ).rename packSlots))))))

theorem gh_moving_packed_closed (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (ghMovingPackedTest φ).FreeClosed :=
  ⟨oc_pair_m_freeClosed _ _ _ rfl rfl rfl,oc_pair_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_moving_pinned_closed φ cl)⟩

set_option maxHeartbeats 6200000 in
theorem gh_moving_packed_read (real : Baire_d J w R) (dc : Dc_d J w)
    (space : ∀ z, M.mem z H ↔ Kh_counted_d w z) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (first : GhPairCert J H r d z) (second : GhPairCert J H z s index)
    (xr : M.mem x R) :
    Kh_truth_d e (Kh_counted_d w) (Kh_form_m.of_formula_l (ghMovingPackedTest φ)
        (gh_moving_packed_closed φ cl)) (fun i => [x,index].get i) ↔ GhMovingPinned Z φ w x r d s := by
  have xh := gh_hc_space_reals Z real space x xr
  let ne : Nonempty {u // M.mem u H} := ⟨⟨x,xh⟩⟩
  let N := rt_model_l H ne
  let xx : N.Domain := ⟨x,xh⟩
  let ii : N.Domain := ⟨index,second.2.2.1⟩
  let η : Env N 2 := ⟨Fin.cases xx (fun _ => ii),fun _ => ii⟩
  have tr := gh_hc_space_transitive space
  have rud := gh_hc_space_closed Z dc real space
  let P := rt_pair_l tr ne Z.1 (gh_rud_pair Z rud)
  have eq : (fun i => (η.bound i).val) = (fun i => [x,index].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have sem := gh_hc_space_formula Z (R:=e) space ne _ (gh_moving_packed_closed φ cl) η
  rw [eq] at sem
  refine sem.trans ?_
  have left (rr dd ss zz : N.Domain) :=
    (oc_pair_sat_l P (rt_model_ext_l Z.1 tr ne) ((((η.push rr).push dd).push ss).push zz) (.bound 3) (.bound 2) .newest).trans
      (gh_pair_cert_read Z tr ne rud _ _ _)
  have right (rr dd ss zz : N.Domain) :=
    (oc_pair_sat_l P (rt_model_ext_l Z.1 tr ne) ((((η.push rr).push dd).push ss).push zz) .newest (.bound 1) (.bound 5)).trans
      (gh_pair_cert_read Z tr ne rud _ _ _)
  have pin (rr dd ss zz : N.Domain) :=
    gh_moving_pinned_read Z dc real space ne φ cl
      (Env.reindex ((((η.push rr).push dd).push ss).push zz) packSlots)
  simp only [ghMovingPackedTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  constructor
  · rintro ⟨rr,dd,ss,zz,one,two,ok⟩
    have A := (left rr dd ss zz).mp one
    have B := (right rr dd ss zz).mp two
    obtain ⟨ez,es⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z B) (gh_pair_cert_ambient Z second)
    have AA : GhPairCert J H rr.val dd.val z := ez ▸ A
    obtain ⟨er,ed⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z AA) (gh_pair_cert_ambient Z first)
    have out : GhMovingPinned Z φ w x rr.val dd.val ss.val := (pin rr dd ss zz).mp ok
    exact er ▸ ed ▸ es ▸ out
  intro ok
  let rr : N.Domain := ⟨r,first.1⟩
  let dd : N.Domain := ⟨d,first.2.1⟩
  let ss : N.Domain := ⟨s,second.2.1⟩
  let zz : N.Domain := ⟨z,first.2.2.1⟩
  exact ⟨rr,dd,ss,zz,(left rr dd ss zz).mpr first,(right rr dd ss zz).mpr second,(pin rr dd ss zz).mpr ok⟩

#print axioms gh_moving_packed_read
end UltimateL.Intro.RankMarker
