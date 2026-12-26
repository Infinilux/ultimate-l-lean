import UltimateL_WoodinGHNamedOriginalRoot

/-! Regenerate the marked graph in the chosen good seed instead of trying to
move the original graph there. All graphs/indices are computed from internal
objects; the input root's literal formula, point, positive and uniqueness
assertions are unchanged. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_alternative_from_local_root {w R x f g A S T F : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (root : GhNativeRootDecoder (M:=M) T x φ) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  have all : M.MemberSubset R T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨G,gf,go,anchor⟩ := gh_marked_surjection Z real idx all fn onto
  obtain ⟨E,P,er,_,law,edge,wf⟩ := gh_forward_code Z real idx tr gf go
  exact ⟨E,er,gh_trace_of_native_decoder_data Z real dc idx xr er φ cl
    ⟨P,T,G,A,S,wf,law,edge,anchor,sub,seed,⟨st,ready⟩,root⟩⟩

include Z in
private theorem unready {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {T S : N.Domain} (tr : N.TransitiveSet T) (st : N.mem S T)
    (r : GhReadyAt (M:=M) (e.map S) (e.map T) (e.mem.mpr st)) : GhReadyAt (M:=N) S T st := by
  let η : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
  let η' : Env (rt_model_l (e.map T) ⟨⟨e.map S,e.mem.mpr st⟩⟩) 1 :=
    ⟨fun _ => ⟨e.map S,e.mem.mpr st⟩,fun _ => ⟨e.map S,e.mem.mpr st⟩⟩
  have h := (ghReady_sat_l (rt_model_ext_l Z.1 (image_transitive_l e.map e.full tr) _) η' .newest).mpr r
  exact (ghReady_sat_l (rt_model_ext_l W.1 tr _) η .newest).mp
    ((gh_unary_on_image e tr st (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr h)

set_option maxHeartbeats 2000000 in
theorem gh_named_original_root_iff_alternative_graph {w R θ B S x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R S) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    GhNamedOriginalRoot Z R θ S x φ ↔ ∃ E, M.MemberSubset E R ∧ La_d S E ∧
      Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  constructor
  · rintro ⟨a,u,_,T,G,ha,hu,ht,hg,ar,seed,_,_,tr,fn,onto,⟨st,ready⟩,root⟩
    let L := relativeModel Z S
    let W := la_model_zf_l S Z t.transitive
    let k := ZF.modelsKP W
    let I := kp_pair_l k
    let j := la_inner_l Z t.transitive
    let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
    let r := t.real Z
    let a' : L.Domain := ⟨a,ha⟩
    let u' : L.Domain := ⟨u,hu⟩
    let t' : L.Domain := ⟨T,ht⟩
    let g' : L.Domain := ⟨G,hg⟩
    obtain ⟨x',xr',rfl⟩ := (e.full r x).mp xr
    obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
    obtain rfl : w=v.val := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv.1)
    obtain ⟨f',gidx,ii⟩ := kc_index_exists_l W hv.1
    obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l W Z e.map e.inj e.full hv.1)
    obtain ⟨U,us⟩ := seed_exists W a' r
    have eq : U=u' := Subtype.ext ((us.image Z W j).unique Z seed)
    have tn : L.TransitiveSet t' := fun b h c cb => tr b.val h c.val cb
    have fl := fn0_function_l k ((rq_fn_image_l W Z e.map e.inj e.full r t' g').mpr (fn0_of_function_l K fn))
    have ol : L.IsSetSurjectiveOnto I g' r t' := by
      intro b bt
      obtain ⟨c,cr,cb⟩ := onto b.val bt
      obtain ⟨v,vr,rfl⟩ := (e.full r c).mp cr
      exact ⟨v,vr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 v b g').mpr cb⟩
    have ri := unready Z W e tn (show L.mem u' t' from st) ready
    have di := (gh_exact_native_root_full_image e tn cl).mpr (show GhNativeRootDecoder (M:=M) (e.map t') (e.map x') φ from root)
    obtain ⟨D,dr,yes⟩ := gh_alternative_from_local_root W (A:=a') (S:=u') (T:=t') (F:=g') hv (gh_relative_dc_of_dc Z real dc br t v hv.1) ii xr'
      (show L.MemberSubset a' r from fun b h => ar b.val h) (eq ▸ us) tn fl ol st ri φ cl di
    let args : Fin 3 → L.Domain := fun i => [x',f',gidx].get i
    have eqv : e.map ∘ args = (fun i => [e.map x',e.map f',e.map gidx].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    have imm := rt_truth_of_full_real_set e (A:=D) (R:=r) (ghTraceReal φ cl) args
    rw [eqv] at imm
    exact ⟨D.val,(image_subset_iff_l e.map e.inj e.full).mpr dr,D.property,imm.mp yes⟩
  · rintro ⟨E,er,es,accepted⟩
    exact gh_actual_named_original_root Z real dc th br t xr idx er es φ cl accepted

/-- This is the *external trace* conclusion: no assertion that E in Γ
has an internal homogeneous representation in an unrelated AD model. -/
theorem gh_alternative_original_graph_in_trace {w R θ Γ B S x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (trace : Trace (M:=M) R Γ) (bg : M.mem B Γ) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R S) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (root : GhNamedOriginalRoot Z R θ S x φ) :
    ∃ E, M.mem E Γ ∧ La_d S E ∧ Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  obtain ⟨E,er,es,yes⟩ := (gh_named_original_root_iff_alternative_graph Z real dc th br t xr idx φ cl).mp root
  obtain ⟨a,U,pa,tc,law⟩ := trace
  let s : Seed (M:=M) Γ R U := ⟨a,fun z => (pa z).trans or_comm,tc⟩
  let W := la_model_zf_l U Z s.transitive
  let j := la_inner_l Z s.transitive
  let b : (relativeModel Z U).Domain :=
    ⟨B,la_transitive_l U (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) bg⟩
  obtain ⟨V,v⟩ := seed_exists W b (s.real Z)
  have h : V.val=S := (v.image Z W j).unique Z t
  have sm : La_d U S := h ▸ V.property
  exact ⟨E,(law E).mpr ⟨er,la_seed_mono_l Z s.transitive sm es⟩,es,yes⟩

#print axioms gh_alternative_original_graph_in_trace
#print axioms gh_named_original_root_iff_alternative_graph
end UltimateL.Intro.RankMarker
