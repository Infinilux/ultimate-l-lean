import UltimateL_WoodinGHSelectionGap

/-! Only the lower failure set uses the canonical decoder. On the
upper side one may choose a different formula for the one successful
input. The UB certificate may also come from a different set. -/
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



def GhSelectedDecoder (w r x f g : K.Domain) (R : M.Domain) : Prop :=
  ∃ (φ : Formula 1 2) (cl : φ.FreeClosed) (E : M.Domain),
    Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x.val.val,f.val.val,g.val.val].get j) ∧
    GhFiniteHits Z r.val R E (ghRealQueries (ghTraceReal φ cl)) ∧
    ∃ F : M.Domain, (∀ b : H.Domain, H.mem b r.val → (M.mem b.val F ↔ M.mem b.val E)) ∧
      GhNegativeSystems Z d w.val (fun b => M.mem b F)

set_option maxHeartbeats 2300000 in
theorem gh_pass_of_selected_decoder {w r x f g : K.Domain} {R : M.Domain}
    (count : ∃ h : Nat → H.Domain, Function.Surjective h)
    (pc : Wd_proper_d (pairs k)) (trace : K.SatisfiesSentence traceSentence)
    (real : Baire_d (pairs k) w r) (upper : Baire_d J w.val.val R)
    (xr : K.mem x r) (idx : Kc_index_d (pairs k) w f g)
    (selected : GhSelectedDecoder Z d w r x f g R) : GhFixedPass k w r x := by
  obtain ⟨φ,cl,E,pass,hits,F,agree,systems⟩ := selected
  obtain ⟨T,old,cert⟩ := gh_local_code_of_systems Z d k real count (E := F) systems
  have tr (b) : H.mem b T ↔ H.mem b r.val ∧ M.mem b.val E := by
    rw [old b]
    exact and_congr_right (agree b)
  let e : FullMap K H := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l I d.rank) d.ne⟩
  have lower := cut_baire_up W d D real
  have sub : H.MemberSubset T r.val := fun b h => ((tr b).mp h).1
  let ψ := ghTraceReal φ cl
  let args : Fin 3 → H.Domain := fun j => [x.val,f.val,g.val].get j
  have rr : ∀ j, H.mem (args j) r.val :=
    Fin.cases xr (Fin.cases ((real.2 f).mpr (fn0_function_l (ZF.modelsKP D) idx.fst))
      (Fin.cases ((real.2 g).mpr (fn0_function_l (ZF.modelsKP D) idx.snd)) (fun j => j.elim0)))
  have seen : Rt_truth_d T r.val ψ args := by
    apply (gh_finite_real_truth Z lower upper tr ψ hits args rr).mpr
    have same : Subtype.val ∘ args = fun j => [x.val.val,f.val.val,g.val.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    exact (congrArg (Rt_truth_d (M := M) E R ψ) same).mpr pass
  have up := idx.image_l D W e.map e.inj e.full real.1
  let refl : FullMap H H := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have graph := (gh_trace_real_truth W (hod_zfc Z) refl lower lower up sub (x := x.val) xr φ cl).mp seen
  have small := gh_count_submodel count e.map e.inj
  have mn : GhMinimumIn k := gh_minimum_in_of_trace k small pc trace
  have code := gh_descent_of_trace_graph_in Z d k mn real up (x := x) cl graph cert
  obtain ⟨v,U,Γ,hr,top,law⟩ := (satisfies_trace D).mp trace
  obtain rfl : v = w := hr.1.eq_l k.1 real.1
  obtain rfl : U = r := baire_unique_l (pairs k) k.1 hr real
  exact gh_fixed_of_capture k real top law xr (code.capture _ _ _ real top xr)

#print axioms gh_pass_of_selected_decoder
end UltimateL.Intro.RankMarker
