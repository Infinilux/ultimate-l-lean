import UltimateL_WoodinSteelNativePool
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinCountableRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureBadCandidates

/-! Positive ground-tower transport. Joint completeness is elementary
on actual tower graphs and transfers from a countably closed native
target to the background; no power-set agreement is needed. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)

private set_predicate TowerPass / towerPass_m (w P T) in M :=
  ⟪¬ ∃ E, Rq_bad_test_d(w,P,T,E)⟫

private theorem towerPass_iff {w P T : M.Domain} : TowerPass (M:=M) w P T ↔ Rq_thread_complete_d w P T := by
  constructor
  · intro h C E ft large
    apply Classical.byContradiction
    intro bad
    exact h ⟨E,⟨C,ft⟩,large,bad⟩
  · rintro cc ⟨E,⟨C,ft⟩,large,bad⟩
    exact bad (cc C E ft large)

include Z W in
theorem steel_elementary_joint_tower (j : M.Domain → N.Domain) (el : Elementary j) {w P T : M.Domain}
    (cc : Rq_thread_complete_d w P T) : Rq_thread_complete_d (j w) (j P) (j T) := by
  let ρ : Env M 3 := ⟨fun n => [w,P,T].get n,fun _ => w⟩
  have src := (towerPass_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr (towerPass_iff.mpr cc)
  exact towerPass_iff.mp ((towerPass_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (towerPass_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp src))

include Z W in
/-- For member-full N⊂V with an actual closure operation on omega
sequences of members of N, a single complete N-tower remains jointly
complete for every background sequence of raw large tests. -/
theorem steel_closed_joint_tower (e : FullMap M N) {w P T : M.Domain} {Y : N.Domain}
    (members : ∀ y, N.mem y Y ↔ ∃ a, e.map a = y)
    (closed : ∀ F, Fn0_d (e.map w) Y F → ∃ F₀ C₀, e.map F₀ = F ∧ Fn0_d w C₀ F₀)
    (cc : Rq_thread_complete_d w P T) :
    Rq_thread_complete_d (e.map w) (e.map P) (e.map T) := by
  intro C A fa large
  let k := ZF.modelsKP Z
  let kn := ZF.modelsKP W
  have en := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) W.1
  have fA := fn0_function_l kn fa
  have into {n a} (na : Rd_entry_d n a A) : N.mem a Y := by
    obtain ⟨u,nu,au⟩ := large n a na
    obtain ⟨_,u,_,_,rfl⟩ := image_entry_pull_l k W.1 e.map e.inj e.full nu
    obtain ⟨v,_,rfl⟩ := (e.full u a).mp au
    exact (members _).mpr ⟨v,rfl⟩
  have ci : N.IsSetFunctionFromTo (kp_pair_l kn) A (e.map w) Y :=
    ⟨fA.1,fA.2.1,fun n nw => (fA.2.2 n nw).imp fun a h => ⟨into h.2,h.2⟩⟩
  obtain ⟨A₀,C₀,rfl,ff⟩ := closed A (fn0_of_function_l kn ci)
  have pulled : Rq_thread_large_d T A₀ := by
    intro n a na
    obtain ⟨u,nu,au⟩ := large (e.map n) (e.map a) ((en n a A₀).mp na)
    obtain ⟨i,u,iu,eq,rfl⟩ := image_entry_pull_l k W.1 e.map e.inj e.full nu
    obtain rfl := e.inj eq
    exact ⟨u,iu,e.mem.mp au⟩
  obtain ⟨f,ff',read⟩ := cc C₀ A₀ ff pulled
  refine ⟨e.map f,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp ff',?_⟩
  intro n a na
  obtain ⟨n,a,na₀,rfl,rfl⟩ := image_entry_pull_l k W.1 e.map e.inj e.full na
  obtain ⟨v,hv,fv,sub⟩ := read n a na₀
  exact ⟨e.map v,e.mem.mpr hv,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp fv,
    (image_subset_iff_l e.map e.inj e.full).mpr sub⟩

include Z in
/-- Apply the closure field of the actual Woodin strength window, not
a hypothetical ambient coded incidence cover. -/
theorem steel_strength_joint_tower {w κ L X R A V Y S B i κ' : M.Domain}
    (hw : M.IsOmega w) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') :
    let ne : Nonempty {v // M.mem v Y} := ⟨⟨w,strong.omega_mem⟩⟩
    let D := rt_model_l Y ne
    let ω : D.Domain := ⟨w,strong.omega_mem⟩
    ∀ P T : D.Domain, Rq_thread_complete_d ω P T →
      Rq_thread_complete_d w P.val T.val := by
  intro ne D ω P T cc
  obtain ⟨_,d,_,smem,_,_,model⟩ := strong.models
  let ZD := ZFC.models_zf_l (model.membership_l (kp_pair_l (ZF.modelsKP Z)) Z hw smem ne)
  let b : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,
    fun a y => ⟨fun h => ⟨⟨y,strong.transitive a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hy,e⟩ => e ▸ hy⟩⟩
  apply steel_closed_joint_tower ZD Z b (Y:=Y) (w:=ω) (P:=P) (T:=T)
  · intro y; exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,eq⟩ => eq ▸ a.property⟩
  · intro F ff
    obtain ⟨hF,C,hC,fn⟩ := (sc_omega_closed_mem_l (ZF.modelsKP Z) hw strong.transitive smem strong.omega_mem).mp
      strong.closed F ff
    exact ⟨⟨F,hF⟩,⟨C,hC⟩,rfl,(rt_fn_l strong.transitive ne Z.1 ω ⟨C,hC⟩ ⟨F,hF⟩).mpr fn⟩
  · exact cc

#print axioms steel_elementary_joint_tower
#print axioms steel_strength_joint_tower
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
