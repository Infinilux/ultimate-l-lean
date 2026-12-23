import UltimateL_WoodinGHFamilyObstruction
import UltimateL_WoodinGHMarkedDescent

/-! Transfer a single selected solution. The system and the solution
need agree only on HOD reals. No bound on all codes or all tests is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k


def GhSelectedFixed (w r x f g : K.Domain) (R : M.Domain) : Prop :=
  ∃ E : M.Domain, GhFixedGoal (M := M) x.val.val f.val.val g.val.val E R ∧
    GhFiniteHits Z r.val R E (ghRealQueries (ghTraceReal decode decode_closed)) ∧
    ∃ F : M.Domain, (∀ b : H.Domain, H.mem b r.val → (M.mem b.val F ↔ M.mem b.val E)) ∧
      GhNegativeSystems Z d w.val (fun b => M.mem b F)

set_option maxHeartbeats 1800000 in
theorem gh_pass_of_selected_fixed {w r x f g : K.Domain} {R : M.Domain}
    (count : ∃ h : Nat → H.Domain, Function.Surjective h)
    (real : Baire_d (pairs k) w r) (upper : Baire_d J w.val.val R)
    (xr : K.mem x r) (idx : Kc_index_d (pairs k) w f g)
    (selected : GhSelectedFixed Z d w r x f g R) : GhFixedPass k w r x := by
  obtain ⟨E,pass,hits,F,agree,systems⟩ := selected
  obtain ⟨T,old,cert⟩ := gh_local_code_of_systems Z d k real count (E := F) systems
  have tr (b) : H.mem b T ↔ H.mem b r.val ∧ M.mem b.val E := by
    rw [old b]
    exact and_congr_right (agree b)
  let e : FullMap K H := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l I d.rank) d.ne⟩
  have lower := cut_baire_up W d D real
  have sub : H.MemberSubset T r.val := fun b h => ((tr b).mp h).1
  let a : K.Domain := ⟨T,v_subset_mem_l I d.rank r.property sub⟩
  let ψ := ghTraceReal decode decode_closed
  let args : Fin 3 → K.Domain := fun j => [x,f,g].get j
  have rr : ∀ j, K.mem (args j) r :=
    Fin.cases xr (Fin.cases ((real.2 f).mpr (fn0_function_l (ZF.modelsKP D) idx.fst))
      (Fin.cases ((real.2 g).mpr (fn0_function_l (ZF.modelsKP D) idx.snd)) (fun j => j.elim0)))
  have seen : Rt_truth_d a r ψ args := by
    apply (rt_truth_of_full_real_set e ψ args).mpr
    apply (gh_finite_real_truth Z lower upper tr ψ hits (e.map ∘ args)
      (fun i => e.mem.mpr (rr i))).mpr
    have same : Subtype.val ∘ (e.map ∘ args) = fun j => [x.val.val,f.val.val,g.val.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    exact (congrArg (Rt_truth_d (M := M) E R ψ) same).mpr pass
  exact ⟨f,g,idx,a,trivial,fun y h => sub y.val h,
    (localUBAt_iff_cut_ub W d D (a := a)).mp cert,seen⟩

#print axioms gh_pass_of_selected_fixed
end UltimateL.Intro.RankMarker
