import UltimateL_WoodinSteelSharpNamedRows
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
/-! Steel, DMT footnote 15. One normal-measure-large set of indiscernibles
for real-parameter truth in the actual inner set-sized structure, without
a well-order of R in either model and without taking an external truth
predicate for a proper class. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
set_option maxHeartbeats 3400000 in
theorem relative_named_indiscernibles {w R B gg θ κ Q G : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (gf : N.IsSetFunctionFromTo J gg R B)
    (go : N.IsSetSurjectiveOnto J gg R B) (th : Theta J R θ) (inf : N.IsInfiniteCardinal J w κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (wk : N.mem w κ) (tk : N.mem θ κ)
    (measure : Nm_measure_d (M:=M) (e.map κ) U) (c X u : N.Domain) :
    ∃ H, M.mem H U ∧ ∀ (n : N.Domain), N.mem n w → ∀ (s t : M.Domain),
      Fn0_d (e.map n) H s → Fn0_d (e.map n) H t →
      M.IsIncreasingOrdinalSequence I s (e.map n) → M.IsIncreasingOrdinalSequence I t (e.map n) →
      ∃ s₀ t₀, e.map s₀=s ∧ e.map t₀=t ∧
        ∀ a l F z m p, Sformula_d J w a l F z → N.mem m w → Fn0_d m B p →
          (Mc_truth_d J w c X B u n a p s₀ ↔ Mc_truth_d J w c X B u n a p t₀) := by
  obtain ⟨S,F,ws,fn,law⟩ := real_rows_for_named_types W (κ:=κ) (c:=c) (X:=X) (u:=u) real gf go rw.1
  obtain ⟨H,hu,hom⟩ := real_type_rows_homogeneous W Z e real th inf rw ws fn wk tk measure
  have wk' := image_omega_kp_l e.map e.inj e.full W K real.1
  have words := image_fseq_l W Z e.map e.inj e.full real.1 wk' ws
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have sub := measure.ultra.1.1 H hu
  refine ⟨H,hu,?_⟩
  intro n nw s t sh th' si ti
  have sf := sh.mono_target_l sub
  have tf := th'.mono_target_l sub
  obtain ⟨s₀,ss,rfl⟩ := (e.full S s).mp ((words s).mpr ⟨e.map n,e.mem.mpr nw,fn0_function_l K sf⟩)
  obtain ⟨t₀,ts,rfl⟩ := (e.full S t).mp ((words t).mpr ⟨e.map n,e.mem.mpr nw,fn0_function_l K tf⟩)
  obtain ⟨A,_,sa⟩ := fn.2.2 s₀ ss
  obtain ⟨B,_,tb⟩ := fn.2.2 t₀ ts
  obtain rfl := e.inj (hom (e.map n) (e.mem.mpr nw) _ _ sh th' si ti _ _ ((ent _ _ _).mp sa) ((ent _ _ _).mp tb))
  refine ⟨s₀,t₀,rfl,rfl,?_⟩
  intro a l E z m p form mw pf
  exact law form nw mw pf ((image_fn0_weak_iff_l K₀ Z.1 e.map e.inj e.full).mpr sf)
    ((image_fn0_weak_iff_l K₀ Z.1 e.map e.inj e.full).mpr tf) sa tb

set_option maxHeartbeats 3400000 in
theorem relative_real_indiscernibles {w R θ κ Q G : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (inf : N.IsInfiniteCardinal J w κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (wk : N.mem w κ) (tk : N.mem θ κ)
    (measure : Nm_measure_d (M:=M) (e.map κ) U) (c X u : N.Domain) :
    ∃ H, M.mem H U ∧ ∀ (n : N.Domain), N.mem n w → ∀ (s t : M.Domain),
      Fn0_d (e.map n) H s → Fn0_d (e.map n) H t →
      M.IsIncreasingOrdinalSequence I s (e.map n) → M.IsIncreasingOrdinalSequence I t (e.map n) →
      ∃ s₀ t₀, e.map s₀=s ∧ e.map t₀=t ∧
        ∀ a l F z m p, Sformula_d J w a l F z → N.mem m w → Fn0_d m R p →
          (Mc_truth_d J w c X R u n a p s₀ ↔ Mc_truth_d J w c X R u n a p t₀) := by
  obtainₛ f,id := ⟪idₛ(R)⟫ using J
  exact relative_named_indiscernibles W Z e real id.1.1 id.2 th inf rw wk tk measure c X u

#print axioms relative_real_indiscernibles
end UltimateL.Intro.RankMarker.SteelCaseTwo
