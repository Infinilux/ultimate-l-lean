import UltimateL_WoodinGHReadyRootsCofinal

/-! Uniform simultaneous reflection of ordinal definability. The queries
for every real use the *same* Jensen carrier and one fixed graph, with
no false positives. This is not a presentation theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_raw_decode_iff_od {x : M.Domain} :
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env M 1) (gh_raw_od_m decode) ↔
      Od_d (M := M) x := by
  refine ⟨?_,gh_decode_at_od Z⟩
  intro test
  obtain ⟨q,_,law⟩ := (gh_raw_od_model_truth M x decode decode_closed).mp test
  have self := (law x).mpr (fun _ => Iff.rfl)
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => q),fun _ => q⟩
  exact (od_code_range_l J Z).mpr ⟨q,(od_eval_sat_l J Z.1 ρ (.bound 1) .newest).mp self⟩

set_option maxHeartbeats 1900000 in
/-- The fixed initial segment can be arbitrary, and the selected level
gets the ambient OD test right simultaneously on the entire segment. -/
theorem gh_ready_uniform_root_above_segment {w R θ A S L G : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y)
    (trL : M.TransitiveSet L) (sl : M.mem S L)
    (gF : M.IsSetFunctionFromTo J G R L) (gO : M.IsSetSurjectiveOnto J G R L) :
    ∃ β B H, M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β B ∧
      M.TransitiveSet B ∧ M.MemberSubset L B ∧
      M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      (∃ st : M.mem S B, GhReadyAt (M := M) S B st) ∧
      (∀ x, M.mem x L → (GhNativeRootDecoder (M := M) B x decode ↔ Od_d (M := M) x)) := by
  obtain ⟨f,fn,onto⟩ := seed_surjected_by_reals Z real ar seed
  have trS := seed.transitive
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let tag : Lr_formula := ⟨1,gh_raw_od_m decode,gh_raw_od_closed decode decode_closed⟩
  obtain ⟨α,U,v,_,lu,ref⟩ := ZF.lr_finite_l J Z [test,tag] L
  have trU := v_transitive_l J v
  have lU : M.MemberSubset L U := trU L lu
  obtain ⟨B,H,tB,lB,hF,hO,move⟩ :=
    gh_hull_fix_initial_segment Z real trS fn onto trU lU trL sl gF gO (fun y _ => all y)
  have sU := lU S sl
  have sB := lB S sl
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,sU⟩⟩) 1 := ⟨fun _ => ⟨S,sU⟩,fun _ => ⟨S,sU⟩⟩
  let ν : Env (rt_model_l B ⟨⟨S,sB⟩⟩) 1 := ⟨fun _ => ⟨S,sB⟩,fun _ => ⟨S,sB⟩⟩
  have ready : GhReady_d S :=
    ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  have rr : Lr_reflect_d (M := M) (ghReady_m .newest) U := ref test (.head _)
  have inside := (rr ρ (fun _ => sU)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready)
  have localU := (sc_relative_sat_l trU _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl
    (fun i => Fin.cases rfl (fun k => k.elim0) i)).mp inside
  have localB := (move S sl sB sU (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr localU
  have good : GhReadyAt (M := M) S B sB :=
    (ghReady_sat_l (rt_model_ext_l Z.1 tB _) ν .newest).mp localB
  obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z tB sB good
  have cover := partialRealCode_of_surjection Z (fun _ => id) hF hO
  have rrX : Lr_reflect_d (M := M) (gh_raw_od_m decode) U := ref tag (.tail _ (.head _))
  refine ⟨β,B,H,partial_level_below_theta Z th trS lev cover,lim,lev,tB,lB,hF,hO,⟨sB,good⟩,?_⟩
  intro x xl
  have xU := lU x xl
  have xB := lB x xl
  let ρx : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let ηx : Env (rt_model_l U ⟨⟨x,xU⟩⟩) 1 := ⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩
  have cl := gh_raw_od_closed decode decode_closed
  have sx := sc_relative_sat_l trU _ (gh_raw_od_m decode) cl ηx (ρx.push U)
    .newest (fun i => .bound i.succ) rfl (fun i => Fin.cases rfl (fun k => k.elim0) i)
  have agree := (move x xl xB xU _ cl).trans (sx.symm.trans
    ((rrX ρx (fun _ => xU)).symm.trans (gh_raw_decode_iff_od Z)))
  exact ⟨fun ⟨_,h⟩ => agree.mp h,fun h => ⟨xB,agree.mpr h⟩⟩

set_option maxHeartbeats 1600000 in
/-- One level answers all OD queries on reals, with exactly the same
formula as the ambient test. Its lower height cutoff is arbitrary. -/
theorem gh_ready_uniform_roots_cofinal {w R θ A S ℓ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y)
    (lt : M.mem ℓ θ) :
    ∃ β B H, M.mem ℓ β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β B ∧
      M.TransitiveSet B ∧ M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      (∃ st : M.mem S B, GhReadyAt (M := M) S B st) ∧
      (∀ x, M.mem x R → (GhNativeRootDecoder (M := M) B x decode ↔ Od_d (M := M) x)) := by
  let zf := ZF.models_kpi_l Z
  obtain ⟨γ,gt,lg⟩ := (gh_theta_limit Z real th).2.2 ℓ lt
  obtain ⟨L,dγ⟩ := ja_value_exists_l S zf γ
  have lv : Ja_d (M := M) S γ L := ⟨th.1.mem gt,dγ⟩
  have ll := ja_ordinal_subset_l zf seed.transitive lv.1 dγ ℓ lg
  obtain ⟨G,gF,gO⟩ := ja_below_theta_surjected_by_reals Z real th gt ar seed lv
  have tl := ja_transitive_l S zf seed.transitive lv.2
  have sl : M.mem S L := by
    obtain ⟨a,ag,min⟩ := KP.mem_minimal_exists_d K ⟨ℓ,lg⟩
    obtain ⟨D,d⟩ := ja_value_exists_l S zf a
    have eq := Relative.ja_zero_l S zf (fun v va => min v (lv.1.transitive a ag v va) va) d
    exact eq ▸ ja_mem_l S zf ag d lv.2
  obtain ⟨β,B,H,bt,lim,lev,tB,lB,hF,hO,⟨st,ready⟩,root⟩ :=
    gh_ready_uniform_root_above_segment Z real th ar seed all tl sl gF gO
  have lb := ((gh_native_jensen_ready_height Z lev tB st ready).2 ℓ).mpr ⟨lB ℓ ll,th.1.mem lt⟩
  refine ⟨β,B,H,lb,bt,lim,lev,tB,hF,hO,⟨st,ready⟩,fun x xr => root x ?_⟩
  obtain ⟨p,pr,tc⟩ := seed
  exact tl S sl x (tc.1 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))) x xr)

set_option maxHeartbeats 1700000 in
/-- A simultaneous tagged real graph for all OD reals. No homogeneous
presentation is claimed for that graph; if one exists it works for all
roots at once. -/
theorem gh_uniform_root_trace_graph {w R θ A S ℓ f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (lt : M.mem ℓ θ) :
    ∃ β B E, M.mem ℓ β ∧ M.mem β θ ∧ Ja_d (M := M) S β B ∧
      (∃ st : M.mem S B, GhReadyAt (M := M) S B st) ∧
      M.MemberSubset E R ∧
      (∃ P F, Wc_map_d R P B F ∧ GhLiteralAnchors (M := M) w R f g F ∧
        ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
          ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
      ∀ x, M.mem x R →
        (Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i) ↔
          Od_d (M := M) x) := by
  obtain ⟨β,B,H,lb,bt,_,lev,tr,fn,onto,⟨st,ready⟩,root⟩ :=
    gh_ready_uniform_roots_cofinal Z real th ar seed all lt
  have rb : M.MemberSubset R B := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨F,ff,fo,mark⟩ := gh_marked_surjection Z real idx rb fn onto
  obtain ⟨E,P,er,_,read,edge,wf⟩ := gh_forward_code Z real idx tr ff fo
  refine ⟨β,B,E,lb,bt,lev,⟨st,ready⟩,er,⟨P,F,wf,mark,read⟩,?_⟩
  intro x xr
  rw [gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed]
  refine ⟨?_,fun od => ⟨P,B,F,A,S,wf,read,edge,mark,ar,seed,⟨st,ready⟩,(root x xr).mpr od⟩⟩
  rintro ⟨D,T,G,_,_,wf',read',_,_,_,_,_,test⟩
  have same : Wc_map_d R P T G := by
    refine ⟨wf'.transitive,wf'.function,wf'.onto,?_⟩
    intro a aR y yt ay z zt
    refine (wf'.equation a aR y yt ay z zt).trans (exists_congr fun b => ?_)
    exact and_congr Iff.rfl (and_congr ((read' b a).trans (read b a).symm) Iff.rfl)
  have eq := same.unique_l Z wf
  exact (root x xr).mp (eq ▸ test)

#print axioms gh_raw_decode_iff_od
#print axioms gh_ready_uniform_root_above_segment
#print axioms gh_ready_uniform_roots_cofinal
#print axioms gh_uniform_root_trace_graph
end UltimateL.Intro.RankMarker
