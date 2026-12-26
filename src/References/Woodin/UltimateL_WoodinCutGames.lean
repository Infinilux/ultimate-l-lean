import UltimateL_WoodinADLayer

/-! Absoluteness of the spaces and moves of an internal length-ω game.
Induction is carried out in the cut, including for nonstandard numbers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

include k in
theorem cut_function_iff {f a b : K.Domain} :
    K.IsSetFunctionFromTo J f a b ↔ M.IsSetFunctionFromTo I f.val a.val b.val := by
  have equ := rt_fn_l tr d.ne Z.1 a b f
  exact ⟨fun h => fn0_function_l (ZF.modelsKP Z) (equ.mp (fn0_of_function_l (ZF.modelsKP k) h)),
    fun h => fn0_function_l (ZF.modelsKP k) (equ.mpr (fn0_of_function_l (ZF.modelsKP Z) h))⟩

theorem cut_baire_up {w r : K.Domain} (real : Baire_d J w r) :
    Baire_d I w.val r.val := by
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  have full := rank_inclusion tr d.ne
  obtain rfl := KP.kp_omega_image_eq_l (ZF.modelsKP k) (ZF.modelsKP Z)
    Subtype.val (fun _ _ h => Subtype.ext h) full real.1 hw
  refine ⟨hw, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := (full r x).mp hx
    exact (cut_function_iff Z d k).mp ((real.2 a).mp ha)
  · intro f
    let a : K.Domain := ⟨x, graph_low Z d k (r := w) (a := w) f⟩
    exact (real.2 a).mpr ((cut_function_iff Z d k).mpr f)

theorem cut_finite_up {w t : K.Domain} (fin : Fseq_space_d J w w t) :
    Fseq_space_d I w.val w.val t.val := by
  have full := rank_inclusion tr d.ne
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := (full t x).mp hx
    obtain ⟨n, hn, fn⟩ := (fin a).mp ha
    exact ⟨n.val, hn, (cut_function_iff Z d k).mp fn⟩
  · rintro ⟨n, hn, fn⟩
    obtain ⟨i, hi, rfl⟩ := (full w n).mp hn
    let a : K.Domain := ⟨x, graph_low Z d k (r := i) (a := w) fn⟩
    exact (fin a).mpr ⟨i, hi, (cut_function_iff Z d k).mpr fn⟩

theorem cut_even_iff {w : K.Domain} (hw : K.IsOmega w) (hw' : M.IsOmega w.val) :
    ∀ n : K.Domain, K.mem n w → (Gm_even_d J w n ↔ Gm_even_d I w.val n.val) := by
  obtainₛ E, he := ⟪n ∈ w.val | gm_even_sat_l(w.val,n)⟫ using I
  let e : K.Domain := ⟨E, v_subset_mem_l I d.rank w.property (fun n hn => ((he n).mp hn).1)⟩
  have he' (i : K.Domain) (hi : K.mem i w) :
      K.mem i e ↔ Gm_even_d I w.val i.val := (he i.val).trans (and_iff_right hi)
  have full := rank_inclusion tr d.ne
  apply hw.induction (fun n => Gm_even_d J w n ↔ Gm_even_d I w.val n.val)
  · obtainₛ D, hd := ⟪n ∈ w | gm_even_sat_l(w,n) ↔ n ∈ e⟫ using J
    refine ⟨D, fun n => (hd n).trans ?_⟩
    exact and_congr_right fun hn => iff_congr Iff.rfl (he' n hn)
  · intro n empty
    have emp (x) (hx : M.mem x n.val) : False := by
      obtain ⟨a, ha, _⟩ := (full n x).mp hx
      exact empty a ha
    exact iff_of_true (gm_even_zero_l J k hw empty) (gm_even_zero_l I Z hw' emp)
  · intro n hn ih m sm
    have up := image_successor_l (hEN := Z.1) Subtype.val
      (fun _ _ h => Subtype.ext h) full k.1 sm
    exact (gm_even_successor_l J k hw hn sm).trans
      ((not_congr ih).trans (gm_even_successor_l I Z hw' hn up).symm)

#print axioms cut_baire_up
#print axioms cut_finite_up
#print axioms cut_even_iff
end UltimateL.Intro.RankMarker
