import UltimateL_WoodinGHFamilyUnion

/-! If the fixed existential test fails in the cut, a family deciding
old membership can still be analysed without a low code. Its union has
a trace in the cut. Every such trace fails universal Baireness provided
the projected real tests have old witnesses. -/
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

set_option maxHeartbeats 1800000 in
theorem gh_family_bad_trace {w r x f g : K.Domain} {R : M.Domain}
    (real : Baire_d (pairs k) w r) (upper : Baire_d J w.val.val R)
    (xr : K.mem x r) (idx : Kc_index_d (pairs k) w f g)
    (fail : ¬ GhFixedPass k w r x) (hit : GhRealHitAt Z r.val R)
    {m} {v : Fin m → H.Domain} (vr : ∀ i, H.mem (v i) r.val)
    {pin : Rt_form_m m} (decides : GhDecidesOld Z r.val R v pin)
    {E : M.Domain} (er : M.MemberSubset E R) (family : Rt_truth_d E R pin (Subtype.val ∘ v))
    (pass : Rt_truth_d E R (ghTraceReal decode decode_closed)
      (fun j => [x.val.val,f.val.val,g.val.val].get j)) :
    ∃ (U : M.Domain) (T : K.Domain), Od_d U ∧
      GhFamilyUnion (M := M) R (Subtype.val ∘ v) pin U ∧
      (∀ b, H.mem b T.val ↔ H.mem b r.val ∧ M.mem b.val U) ∧
      Rt_truth_d T r (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j) ∧
      ¬ UniversalBaire (M := K) w r T := by
  let e : FullMap K H := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l I d.rank) d.ne⟩
  have lower := cut_baire_up W d D real
  obtain ⟨U,T,od,law,tr,trace⟩ := gh_trace_of_family Z lower upper decides
  have sub : H.MemberSubset T r.val := fun b h => ((tr b).mp h).1
  let a : K.Domain := ⟨T,v_subset_mem_l I d.rank r.property sub⟩
  let ψ := ghTraceReal decode decode_closed
  let args : Fin 3 → K.Domain := fun j => [x,f,g].get j
  have rr : ∀ j, K.mem (args j) r :=
    Fin.cases xr (Fin.cases ((real.2 f).mpr (fn0_function_l (ZF.modelsKP D) idx.fst))
      (Fin.cases ((real.2 g).mpr (fn0_function_l (ZF.modelsKP D) idx.snd)) (fun j => j.elim0)))
  have seen : Rt_truth_d a r ψ args := by
    apply (rt_truth_of_full_real_set e ψ args).mpr
    apply (gh_family_truth Z lower upper hit vr trace ψ (e.map ∘ args)
      (fun i => e.mem.mpr (rr i)) er family).mpr
    have same : Subtype.val ∘ (e.map ∘ args) = fun j => [x.val.val,f.val.val,g.val.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    exact (congrArg (Rt_truth_d (M := M) E R ψ) same).mpr pass
  exact ⟨U,a,od,law,tr,seen,fun ub =>
    fail ⟨f,g,idx,a,trivial,fun y h => sub y.val h,ub,seen⟩⟩

#print axioms gh_family_bad_trace
end UltimateL.Intro.RankMarker
