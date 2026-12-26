import UltimateL_WoodinGHReadyLeastUniform
import UltimateL_WoodinGHLimitOD
import UltimateL_WoodinGHSplitNames

/-! The least simultaneous layer itself supports a genuine single graph.
At a degree minimum, even a layer only required to capture the positives
has no spurious positives. No homogeneous presentation is assumed or proved. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_defined_of_native_root {T x : M.Domain} (tr : M.TransitiveSet T)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (root : GhNativeRootDecoder (M := M) T x φ) :
    DefinedOn (M := M) T x := by
  obtain ⟨hx,raw⟩ := root
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,hx⟩⟩
  let N := rt_model_l T n
  let a : N.Domain := ⟨x,hx⟩
  obtain ⟨q,oq,law⟩ := (gh_raw_od_model_truth N a φ cl).mp raw
  let ρ : Env N 1 := ⟨fun _ => q,fun _ => q⟩
  have ord : M.IsOrdinal q.val := ((rt_model_delta_l tr n (KP.ord0_delta_l .newest) ρ).trans
    (KP.ord0_sat_l K (image_env_l Subtype.val ρ) .newest)).mp oq
  refine ⟨hx,q.val,ord,q.property,φ,cl,?_⟩
  intro y hy z
  let b : N.Domain := ⟨y,hy⟩
  have sat := sc_relative_sat_l tr n φ cl (⟨Fin.cases b (fun _ => q),fun _ => q⟩ : Env N 2)
    (((⟨fun i => [q.val,z].get i,fun _ => q.val⟩ : Env M 2).push y).push T)
    .newest (fun i => .bound i.succ.castSucc) rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  exact sat.trans ((law b).trans ⟨fun h => congrArg Subtype.val
    ((rt_model_ext_l Z.1 tr n).eq_of_same_members b a h),
    fun h => by rw [show b = a from Subtype.ext h]; exact fun _ => Iff.rfl⟩)

theorem gh_true_od_of_root {w R A S I x b : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I)
    (mn : GhDegreeMinimum Z R I)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (root : GhRootAt (M := M) S x b) : Od_d x := by
  obtain ⟨T,_,tr,⟨st,ready⟩,hit⟩ := root
  exact gh_od_of_ready_limit Z real finite mn ar seed tr st ready
    (gh_defined_of_native_root Z tr decode_closed hit)

theorem gh_exact_common_root_iff {w R A S I b : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I)
    (mn : GhDegreeMinimum Z R I)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S) :
    GhCommonRoot (M := M) R S b ↔
      ∃ T, Ja_d (M := M) S b T ∧ M.TransitiveSet T ∧
        (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
        ∀ x, M.mem x R → (GhNativeRootDecoder (M := M) T x decode ↔ Od_d x) := by
  constructor
  · intro yes
    obtain ⟨L,_,digits,od,_⟩ := gh_od_clocks Z real.1
    obtain ⟨T,lev,tr,ready,_⟩ := yes L ((real.2 L).mpr digits.1) od
    refine ⟨T,lev,tr,ready,fun x xr => ⟨fun h =>
      gh_true_od_of_root Z real finite mn ar seed (b := b) ⟨T,lev,tr,ready,h⟩,?_⟩⟩
    intro ox
    obtain ⟨D,ld,_,_,good⟩ := yes x xr ox
    obtain rfl := Relative.ja_value_unique_l S (ZF.models_kpi_l Z) ld.2 lev.2
    exact good
  rintro ⟨T,lev,tr,ready,agree⟩ x xr ox
  exact ⟨T,lev,tr,ready,(agree x xr).mpr ox⟩

set_option maxHeartbeats 1600000 in
theorem gh_graph_at_common_root {w R θ A S I b f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (finite : Fseq_space_d J w w I)
    (mn : GhDegreeMinimum Z R I)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (bt : M.mem b θ) (common : GhCommonRoot (M := M) R S b) :
    ∃ T E, Ja_d (M := M) S b T ∧ M.TransitiveSet T ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
      M.MemberSubset E R ∧
      (∃ P F, Wc_map_d R P T F ∧ GhLiteralAnchors (M := M) w R f g F ∧
        ∀ a d, Rd_entry_d a d P ↔ M.mem a R ∧ M.mem d R ∧
          ∃ c, GhCodePair w f g a d c ∧ M.mem c E) ∧
      ∀ x, M.mem x R →
        (Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i) ↔
          Od_d (M := M) x) := by
  obtain ⟨T,lev,tr,⟨st,ready⟩,root⟩ :=
    (gh_exact_common_root_iff Z real finite mn ar seed).mp common
  obtain ⟨_,fn,onto⟩ := ja_below_theta_surjected_by_reals Z real th bt ar seed lev
  have rb : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨F,ff,fo,mark⟩ := gh_marked_surjection Z real idx rb fn onto
  obtain ⟨E,P,er,_,read,edge,wf⟩ := gh_forward_code Z real idx tr ff fo
  refine ⟨T,E,lev,tr,⟨st,ready⟩,er,⟨P,F,wf,mark,read⟩,?_⟩
  intro x xr
  rw [gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed]
  refine ⟨?_,fun od => ⟨P,T,F,A,S,wf,read,edge,mark,ar,seed,⟨st,ready⟩,(root x xr).mpr od⟩⟩
  rintro ⟨_,Y,_,_,_,wf',_,_,_,ar',seed',⟨sy,ready'⟩,test⟩
  exact gh_od_of_ready_limit Z real finite mn ar' seed' wf'.transitive sy ready'
    (gh_defined_of_native_root Z wf'.transitive decode_closed test)

#print axioms gh_defined_of_native_root
#print axioms gh_true_od_of_root
#print axioms gh_exact_common_root_iff
#print axioms gh_graph_at_common_root
end UltimateL.Intro.RankMarker
