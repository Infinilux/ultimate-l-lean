import ColumnSolovayFull

/-! Good-level syntax and exact evaluation on actual transitive
Jensen layers. All local tests except the Jensen value itself are
bounded in the surrounding universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis

/-- slots: T,S,e,R,x,f,g,p. -/
noncomputable def localGood (ψ : Rt_form_m 3) : Formula 1 8 :=
  .conj (.mem (.bound 1) .newest)
    (.conj (lr_rel_m (ghReady_m .newest) .newest (fun _ : Fin 1 => .bound 1))
      (lr_rel_m (good ψ) .newest (fun i => .bound i.succ.succ)))

theorem localGood_closed (ψ : Rt_form_m 3) : (localGood ψ).FreeClosed :=
  ⟨⟨rfl,rfl⟩,lr_rel_closed_l _ (ghReady_m_freeClosed _ rfl) _ _ rfl (fun _ => rfl),
    lr_rel_closed_l _ (good_closed ψ) _ _ rfl (fun _ => rfl)⟩

theorem localGood_delta (ψ : Rt_form_m 3) : (localGood ψ).IsDelta0 :=
  .conj (.mem ..) (.conj (lr_rel_delta_l ..) (lr_rel_delta_l ..))

/-- slots: a,S,e,R,x,f,g,p. Existence of the *actual* Jensen level
with full readiness and the selected local test. -/
noncomputable def level (ψ : Rt_form_m 3) : Formula 1 8 :=
  .conj (KP.ord0_m .newest)
    (.existsE (.conj (Relative.ja_value_m (.bound 2) (.bound 1) .newest)
      ((localGood ψ).rename (Fin.cases 0 (fun i => i.succ.succ)))))

theorem level_closed (ψ : Rt_form_m 3) : (level ψ).FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl,Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (localGood_closed ψ)⟩

variable {M : Structure.{0}}

def levelEnv (S : M.Domain) (ρ : Env M 6) : Env M 7 := ρ.push S

/-- Actual semantic view of the local bounded test, not an auxiliary
Jensen model axiom. -/
def Local (ψ : Rt_form_m 3) (S T : M.Domain) (ρ : Env M 6) : Prop :=
  Formula.satisfies ((levelEnv S ρ).push T) (localGood ψ)

theorem level_read (ψ : Rt_form_m 3) (S : M.Domain) (ρ : Env M 6) (a : M.Domain) :
    Formula.satisfies ((levelEnv S ρ).push a) (level ψ) ↔
      Formula.satisfies ((levelEnv S ρ).push a) (KP.ord0_m .newest) ∧
      ∃ T, Relative.Ja_value_d S a T ∧ Local ψ S T ρ := by
  simp only [level,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,Relative.ja_value_sat_l,
    Formula.satisfies_rename]
  have eq T : Env.reindex (((levelEnv S ρ).push a).push T)
      (Fin.cases 0 (fun i : Fin 7 => i.succ.succ)) = (levelEnv S ρ).push T := by
    exact Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  simp only [eq,Local]
  rfl

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem local_read (ψ : Rt_form_m 3) {S T : M.Domain} (ρ : Env M 6)
    (tr : M.TransitiveSet T) (vs : ∀ i, M.mem (ρ.bound i) S) :
    Local ψ S T ρ ↔ ∃ st : M.mem S T, GhReadyAt (M:=M) S T st ∧
      Formula.satisfies
        (⟨fun i => ⟨ρ.bound i,tr S st _ (vs i)⟩,fun _ => ⟨S,st⟩⟩ :
          Env (rt_model_l T ⟨⟨S,st⟩⟩) 6) (good ψ) := by
  let η := (levelEnv S ρ).push T
  have ready (st : M.mem S T) :
      Formula.satisfies η (lr_rel_m (ghReady_m .newest) .newest (fun _ : Fin 1 => .bound 1)) ↔
        GhReadyAt (M:=M) S T st := by
    let ν : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
    exact (sc_relative_sat_l tr _ _ (ghReady_m_freeClosed _ rfl) ν η .newest
      (fun _=>.bound 1) rfl (fun _=>rfl)).trans
      (ghReady_sat_l (rt_model_ext_l Z.1 tr _) ν .newest)
  have body (st : M.mem S T) :
      Formula.satisfies η (lr_rel_m (good ψ) .newest (fun i => .bound i.succ.succ)) ↔
      Formula.satisfies
        (⟨fun i => ⟨ρ.bound i,tr S st _ (vs i)⟩,fun _ => ⟨S,st⟩⟩ :
          Env (rt_model_l T ⟨⟨S,st⟩⟩) 6) (good ψ) :=
    sc_relative_sat_l tr _ _ (good_closed ψ) _ η .newest (fun i=>.bound i.succ.succ) rfl (fun _=>rfl)
  change Formula.satisfies η (localGood ψ) ↔ _
  simp only [localGood,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]
  constructor
  · rintro ⟨st,r,b⟩
    exact ⟨st,(ready st).mp r,(body st).mp b⟩
  · rintro ⟨st,r,b⟩
    exact ⟨st,(ready st).mpr r,(body st).mpr b⟩

#print axioms level_read
#print axioms local_read
end EmptyBasis
end UltimateL.Intro.RankMarker
