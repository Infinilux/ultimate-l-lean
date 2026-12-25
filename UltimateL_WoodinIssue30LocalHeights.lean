import UltimateL_WoodinIssue30RichTowerOrder
/-! # Correct lower heights and rank values in the actual local ZFC ground. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t


theorem level_omega : Lₜ.IsOmega nₜ := by
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l zₜ)
  let f := s.ambient hw q t
  have eq : f.map o = f.map nₜ :=
    (image_omega_kp_l f.map f.inj f.full zₜ k ho).eq_l Z.1 hw
  exact f.inj eq ▸ ho

theorem level_n : eₜ.map nₜ = s.stages.n :=
  s.ground.inj ((D.ground.unique_l (s.gp (eₜ.map nₜ))
    (D.ground.omega_l Z hw)).trans s.stages.parameters.1.symm)

include ut q in
theorem height_member : M.mem u.height.val t.level.val :=
  (s.ground.mem u.height t.level).mpr (ZF.v_ordinal_mem_l I Z (t.actual s.ground q).2
    ((s.ground.mem u.height t.height).mp ut))

def localHeight : Lₜ.Domain := ⟨u.height.val,s.height_member q t u ut⟩
def localLevel : Lₜ.Domain := ⟨u.level.val,(s.nested q t u ut).1⟩

theorem local_rank : V_d iₜ (s.localHeight hw q t u ut) (s.localLevel hw q t u ut) := by
  obtain ⟨wd,rank⟩ := t.actual s.ground q
  obtain ⟨_,low⟩ := u.actual s.ground q
  obtain ⟨_,_,_,_,reg,_⟩ := wd.1
  have bd := (s.ground.mem u.height t.height).mp ut
  have lv := ZF.v_mem_l I Z low rank bd
  have av := ZF.v_ordinal_mem_l I Z rank bd
  let U := s.π t.level
  let nu : Nonempty {x // M.mem x U} := ⟨⟨_,lv⟩⟩
  let A : (rt_model_l U nu).Domain := ⟨s.π u.height,av⟩
  let B : (rt_model_l U nu).Domain := ⟨s.π u.level,lv⟩
  let ρ : Env Lₜ 2 := ⟨Fin.cases (s.localLevel hw q t u ut)
    (fun _ => s.localHeight hw q t u ut),fun _ => nₜ⟩
  let η : Env (rt_model_l U nu) 2 := ⟨Fin.cases B (fun _ => A),fun _ => B⟩
  have tr := rank_truth (C:=C) hw D.ground (s.transitive_level t) (v_transitive_l I rank)
    (s.has_level hw q t) nu (s.gp t.level) _ (v_sigma_m_freeClosed (.bound 1) .newest rfl rfl)
    ρ η (Fin.cases (s.gp u.level) (fun _ => s.gp u.height))
  obtain ⟨D',F,dd,fd,cert,_⟩ := vr_source_l Z rank reg.isLimitOrdinal bd low
  exact (v_sigma_sat_l (ZF.modelsKP zₜ) ρ (.bound 1) .newest).mp (tr.mpr
    ((vr_sat_l k (v_transitive_l I rank) nu η (.bound 1) .newest).mpr
      ⟨D',F,dd,fd,fun x _ => cert x⟩))

theorem local_limit :
    Lₜ.IsLimitOrdinal (s.localHeight hw q t u ut) ∧
      Lₜ.mem nₜ (s.localHeight hw q t u ut) := by
  obtain ⟨o,_,ho,od,reg,_⟩ := u.woodin.1
  have nω := image_omega_kp_l eₜ.map eₜ.inj eₜ.full zₜ s.native (s.level_omega hw q t)
  obtain rfl := ho.eq_l s.native.1 nω
  have nw : Lₜ.mem nₜ (s.localHeight hw q t u ut) := od
  refine ⟨⟨v_ordinal_l iₜ (s.local_rank hw q t u ut),⟨nₜ,nw⟩,?_⟩,nw⟩
  intro a ha
  obtain ⟨b,hb,ab⟩ := reg.isLimitOrdinal.2.2 (eₜ.map a) ha
  obtain ⟨c,hc,rfl⟩ := (eₜ.full (s.localHeight hw q t u ut) b).mp hb
  exact ⟨c,hc,eₜ.mem.mp ab⟩

end SmallFactor
#print axioms SmallFactor.local_rank
#print axioms SmallFactor.level_omega
end UltimateL.Intro.WeakCollapse.Steel66
