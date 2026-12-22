import UltimateL_PrelimChartNames
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {E : Structure.{u}} {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

variable (Z : M.Models ZF) (Y : N.Models ZF) (H : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    (e : N.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {P R z p b X T f : M.Domain} {t : Fin 10 → M.Domain}

include Z Y el

theorem elementary_check : Check_d M b X f ↔ Check_d N (j b) (j X) (j f) := by
  let ρ := ((⟨fun _ => b,fun _ => b⟩ : Env M 1).push X).push f
  exact (check_sat_l M Z.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((el _ (check_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (check_sat_l N Y.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))

theorem elementary_gname : Gname_d P b X ↔ Gname_d (j P) (j b) (j X) := by
  let ρ := ((⟨fun _ => P,fun _ => P⟩ : Env M 1).push b).push X
  exact (gname_sat_l Z.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((el _ (gname_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (gname_sat_l Y.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))

theorem elementary_edge : Entry_d M p b R ↔ Entry_d N (j p) (j b) (j R) := by
  let ρ := ((⟨fun _ => p,fun _ => p⟩ : Env M 1).push b).push R
  exact (entry_sat_l M Z.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((el _ (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (entry_sat_l N Y.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))

omit Z Y in
theorem elementary_force {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env M n) :
    Forces_d M P R z φ ρ p ↔ Forces_d N (j P) (j R) (j z) φ (image_env_l j ρ) (j p) := by
  let args : Fin n → Term (n+4) := fun i => .bound i.succ.succ.succ.succ
  let v := (((ρ.push P).push R).push z).push p
  let b : Term (n+4) := .bound ⟨3,by omega⟩
  let r : Term (n+4) := .bound ⟨2,by omega⟩
  let w : Term (n+4) := .bound ⟨1,by omega⟩
  exact (force_at_sat_l φ v args b r w .newest).symm.trans
    ((el _ (force_at_closed_l φ args b r w .newest closed (fun _ => rfl)
      rfl rfl rfl rfl) v).trans (force_at_sat_l φ (image_env_l j v) args b r w .newest))

theorem elementary_chart (a : ForcedChart N (j P) (j R) (j z) (j p) (j b)
    (j X) (j T) (j f) (fun i => j (t i))) :
    ForcedChart M P R z p b X T f t :=
  ⟨(elementary_mem el).mp a.base, (elementary_edge Z Y j el).mpr a.below,
    fun i => (elementary_name Z Y j el).mpr (a.names i),
    (elementary_check Z Y j el).mpr a.rank, (elementary_gname Z Y j el).mpr a.generic,
    (elementary_check Z Y j el).mpr a.table, (elementary_check Z Y j el).mpr a.graph,
    (elementary_force j el chartCode chartCode_closed (chartEnv M t)).mpr a.force⟩

include H ei ef

omit Z el in
theorem pull_gname (wf : WellFounded N.mem) {A c γ : N.Domain}
    (h : Gname_d (e A) (e c) (e γ)) : Gname_d A c γ := by
  refine ⟨pull_name Y H e ei ef (wf.apply γ).transGen h.1, fun u r => ?_⟩
  exact (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Y)) H.1 u r γ).trans
    ((h.2 _ _).trans (and_congr (image_member_l e ei ef)
      (image_check_iff_l e ei ef Y H c r u).symm))

omit Z el in
theorem pull_chart (wf : WellFounded N.mem) {A r w q d L S u : N.Domain}
    {v : Fin 10 → N.Domain} (O : Cond_order_d N A r w) (O' : Cond_order_d D (e A) (e r) (e w))
    (hq : N.mem q A) (ne : q ≠ w)
    (a : ForcedChart D (e A) (e r) (e w) (e q) (e d) (e L) (e S) (e u)
      (fun i => e (v i))) : ForcedChart N A r w q d L S u v := by
  have names : ∀ i, Name_d N A (v i) :=
    fun i => pull_name Y H e ei ef (wf.apply _).transGen (a.names i)
  exact ⟨(image_member_l e ei ef).mp a.base,
    (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Y)) H.1 q d r).mpr a.below, names,
    (image_check_iff_l e ei ef Y H d L _).mpr a.rank, pull_gname Y H e ei ef wf a.generic,
    (image_check_iff_l e ei ef Y H d S _).mpr a.table,
    (image_check_iff_l e ei ef Y H d u _).mpr a.graph,
    (bounded_force_image Y H e ei ef wf O O' chartCode_delta (chartEnv N v)
      (chart_names names) q hq ne).mpr a.force⟩

/-- First reflect across the full rank segment via Δ₀ absoluteness of
forcing. Then use the elementary inverse collapse, not a false claim
that all witnesses in the big universe lie in its range. -/
theorem collapse_chart (wf : WellFounded D.mem) (O : Cond_order_d M P R z)
    (O' : Cond_order_d D (e (j P)) (e (j R)) (e (j z))) (hp : M.mem p P) (ne : p ≠ z)
    (a : ForcedChart D (e (j P)) (e (j R)) (e (j z)) (e (j p)) (e (j b))
      (e (j X)) (e (j T)) (e (j f)) (fun i => e (j (t i)))) :
    ForcedChart M P R z p b X T f t := by
  exact elementary_chart Z Y j el (pull_chart Y H e ei ef (wellFounded_preimage e ei ef wf)
    (elementary_order Z Y j el O) O' ((elementary_mem el).mpr hp)
    (fun eq => ne (el.injective_l Z.1 Y.1 eq)) a)

end UltimateL.Prelim
