import UltimateL_WoodinGHNormPowerStability

/-! The literal real membership diagram of an internally real-named hull
is itself a real set of the true predecessor, whenever the selected
successor has its full internal real powerset. This is not an ordinary
Suslin-tree representation or a full decoder. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 1200000

private set_predicate NormNamedMem / normNamedMem_m (w R f g H G c) in M :=
  ⟪∃ r ∈ R, ∃ s ∈ R, ∃ a ∈ H, ∃ b ∈ H,
    GhCodePair(w,f,g,r,s,c) ∧ rd_entry0_sat_l(r,a,G) ∧ rd_entry0_sat_l(s,b,G) ∧ a ∈ b⟫

include Z in
theorem gh_norm_named_hull_diagram_predecessor {w R f g S α V U FS P H G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j,M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (pu : M.mem P U) (power : ∀ Y,M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (hu : M.mem H U) (gu : M.mem G U) (names : GhNormPartialNames (M:=M) R H G) :
    ∃ D, M.mem D V ∧ M.MemberSubset D R ∧ ∀ r s a b c,
      M.mem r R → M.mem s R → M.mem a H → M.mem b H → Rd_entry_d r a G → Rd_entry_d s b G →
      GhCodePair w f g r s c → (M.mem c D ↔ M.mem a b) := by
  have tv := ja_transitive_l S P₀ ss stage.2
  have tr := jh_step_transitive_l P₀ tv step
  obtain ⟨rud,sub,_⟩ := jh_step_spec_l P₀ step
  have ru := sub R (ja_seed_l S P₀ stage.2 R rs)
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fr := tr R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gr := tr R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ normNamedMem_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (gh_norm_successor_pair_delta ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) (.mem ..) }
  let ρ : Env M 6 := ⟨fun i=>[w,R,f,g,H,G].get i,fun _=>R⟩
  obtain ⟨D,du,law⟩ := gh_norm_successor_separation Z tv step ru φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases fr (Fin.cases gr (Fin.cases hu (Fin.cases gu (fun i=>i.elim0)))))))
  have read c : M.mem c D ↔ M.mem c R ∧ NormNamedMem (M:=M) w R f g H G c := by
    rw [law];simp only [φ,schema_read,normNamedMem_sat_l Z.1];rfl
  have dr : M.MemberSubset D R := fun c cd=>((read c).mp cd).1
  have dv := (gh_norm_successor_no_new_real_sets Z real idx ss stage step nz rs su αu fsu fs pu power D dr).mp du
  refine ⟨D,dv,dr,?_⟩
  intro r s a b c rr sr ah bh ra sb cp
  have cr := (real.2 c).mpr (fn0_function_l K cp.1)
  have realFn y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  rw [read]
  constructor
  · rintro ⟨_,r',rr',s',sr',a',ah',b',bh',cp',ra',sb',ab⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (realFn r rr) (realFn s sr) (realFn r' rr') (realFn s' sr') cp cp'
    obtain rfl := names.unique Z rr ah ah' ra ra'
    obtain rfl := names.unique Z sr bh bh' sb sb'
    exact ab
  · intro ab
    exact ⟨cr,r,rr,s,sr,a,ah,b,bh,cp,ra,sb,ab⟩

#print axioms gh_norm_named_hull_diagram_predecessor
end UltimateL.Intro.RankMarker
