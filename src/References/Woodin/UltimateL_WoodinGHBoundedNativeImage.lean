import UltimateL_WoodinGHCountableTreePositive
import UltimateL_WoodinGHVoteRootCoherence

/-! An actual root of the *original* ordinal decoder over a selected common
Jensen set. A full-member map preserves every quantifier interpreted in this
same set; arbitrary shrinkings of the carrier are not assumed elementary. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

theorem gh_unary_on_image {N M : Structure.{0}} (e : FullMap N M)
    {T x : N.Domain} (tr : N.TransitiveSet T) (hx : N.mem x T)
    (φ : Formula 1 1) (cl : φ.FreeClosed) :
    let L := rt_model_l T ⟨⟨x,hx⟩⟩
    let u : L.Domain := ⟨x,hx⟩
    let L' := rt_model_l (e.map T) ⟨⟨e.map x,e.mem.mpr hx⟩⟩
    let v : L'.Domain := ⟨e.map x,e.mem.mpr hx⟩
    Formula.satisfies (⟨fun _ => u,fun _ => u⟩ : Env L 1) φ ↔
      Formula.satisfies (⟨fun _ => v,fun _ => v⟩ : Env L' 1) φ := by
  intro L u L' v
  let ρ : Env N 1 := ⟨fun _ => x,fun _ => x⟩
  let a : Env L 1 := ⟨fun _ => u,fun _ => u⟩
  let b : Env L' 1 := ⟨fun _ => v,fun _ => v⟩
  let args : Fin 1 → Term 2 := fun i => .bound i.succ
  have down := sc_relative_sat_l tr _ φ cl a (ρ.push T) .newest args rfl
    (Fin.cases rfl (fun i => i.elim0))
  have up := sc_relative_sat_l (image_transitive_l e.map e.full tr) _ φ cl b
    (image_env_l e.map (ρ.push T)) .newest args rfl (Fin.cases rfl (fun i => i.elim0))
  exact down.symm.trans ((delta0_image_l e.map e.inj e.full (lr_rel_delta_l φ .newest args)
    (ρ.push T)).trans up)

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem gh_ready_at_full_image {N : Structure.{0}} (W : N.Models ZF)
    (e : FullMap N M) {T S : N.Domain} (tr : N.TransitiveSet T)
    (st : N.mem S T) (ready : GhReadyAt (M:=N) S T st) :
    GhReadyAt (M:=M) (e.map S) (e.map T) (e.mem.mpr st) := by
  let η : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
  let η' : Env (rt_model_l (e.map T) ⟨⟨e.map S,e.mem.mpr st⟩⟩) 1 :=
    ⟨fun _ => ⟨e.map S,e.mem.mpr st⟩,fun _ => ⟨e.map S,e.mem.mpr st⟩⟩
  have a₁ := (ghReady_sat_l (rt_model_ext_l W.1 tr _) η .newest).mpr ready
  have a₂ := (gh_unary_on_image e tr st (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mp a₁
  exact (ghReady_sat_l (rt_model_ext_l Z.1 (image_transitive_l e.map e.full tr) _) η' .newest).mp a₂

theorem gh_exact_native_root_full_image {N : Structure.{0}} (e : FullMap N M)
    {T x : N.Domain} (tr : N.TransitiveSet T) {φ : Formula 1 2} (cl : φ.FreeClosed) :
    GhNativeRootDecoder (M:=N) T x φ ↔ GhNativeRootDecoder (M:=M) (e.map T) (e.map x) φ := by
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨e.mem.mpr hx,(gh_unary_on_image e tr hx (gh_raw_od_m φ) (gh_raw_od_closed φ cl)).mp h⟩
  · rintro ⟨hx,h⟩
    exact ⟨e.mem.mp hx,(gh_unary_on_image e tr (e.mem.mp hx) (gh_raw_od_m φ) (gh_raw_od_closed φ cl)).mpr h⟩

#print axioms gh_exact_native_root_full_image
end UltimateL.Intro.RankMarker
