import UltimateL_WoodinSteelRejectedFullCatalog
import UltimateL_WoodinSteelMixedCoverage

/-! Pull the unnumbered section-rank chart through the native small
forcing's actual alignment. The result is a single raw graph indexed by
all checked finite tower words, before any ambient enumeration. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private set_predicate RawRead / rawRead_m (π B t a) in N using K :=
  ⟪∃ y, Fseq_recode_d(π,t,y) ∧ rd_entry0_sat_l(y,a,B)⟫

include Z W in
theorem steel_rejected_raw_catalog (CN : N.Models ZFC) {w P Q T κ θ U₀ C J Λ : M.Domain}
    {U' C' J' π A x : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (new : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) U' C' J')
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (pair : N.IsCartesianProduct K (e.map Q) (e.map w) (e.map P)) (words : Fseq_space_d K (e.map w) (e.map Q) A)
    (tree : Tree_d A (e.map T)) (oθ : N.IsOrdinal (e.map θ)) (budget : ¬ N.CardinalLessOrEqual K (e.map θ) A)
    (range : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ)
    (fx : Fn0_d (e.map w) (e.map w) x) (no : ¬ Tp_projection_d K (e.map w) (e.map w) (e.map Q) A (e.map T) x) :
    ∃ K₀ H,
      (∀ t, N.mem t K₀ ↔ (∃ m, N.mem m (e.map w) ∧ Fn0_d m (e.map U₀) t) ∧
        Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ∧ ∃ p, N.mem p t) ∧
      Rq_common_labels_d (e.map U₀) (e.map θ) K₀ (e.map J) (e.map Λ) H := by
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  obtain ⟨D,S,B,dom,labels⟩ := steel_rejected_full_catalog W CN wN pair words tree oθ budget fx no new
  obtain ⟨L,ws⟩ := ZF.fseq_space_exists_l K W wN (e.map U₀)
  obtain ⟨A₀,_,nodes,_⟩ := rq_candidates_l W (P:=e.map P) (Q:=e.map Q) (D:=e.map T) (x:=x) wN ws
  obtainₛ K₀,cut := ⟪t ∈ A₀ | ∃ p, p ∈ t⟫
  have data t : N.mem t K₀ ↔ (∃ m, N.mem m (e.map w) ∧ Fn0_d m (e.map U₀) t) ∧
      Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ∧ ∃ p, N.mem p t := by
    have len : N.mem t L ↔ ∃ m, N.mem m (e.map w) ∧ Fn0_d m (e.map U₀) t :=
      (ws t).trans (exists_congr fun _ => and_congr_right fun _ => ⟨fn0_of_function_l k,fn0_function_l k⟩)
    rw [cut,nodes,len,and_assoc]
  have bound {u v a} (uv : Rd_entry_d u v π) := steel_aligned_label_bound Z W e (a:=a) old new lifted
    (lifted.map.1.1.input_mem_of_pairMember uv) uv
  have rank {y a} (ya : Rd_entry_d y a B) : N.mem a (e.map Λ) := by
    obtain ⟨⟨m,mw,fy⟩,_,p,py⟩ := (dom y).mp (labels.function.bound_l ya).1
    have yf := fn0_function_l k fy
    obtain ⟨i,u,cp⟩ := yf.1.1 p py
    have im := yf.input_mem_of_pairMember (show Rd_entry_d i u y from ⟨p,cp,py⟩)
    obtain ⟨n,_,sc⟩ := wN.exists_predecessor_of_mem_of_nonempty W mw ⟨i,im⟩
    obtain ⟨v,hv,nv⟩ := fy.2.1 n sc.predecessor_mem
    obtain ⟨u,_,uv⟩ := lifted.map.2 v hv
    exact steel_native_label_range_copies Z W e range u a ((bound uv).mpr (labels.labels y a n m v ya fy sc nv))
  obtainₛ H, hf, read := ⟪t ∈ K₀ ↦ a ∈ (e.map Λ) | RawRead(π,B,t,a)⟫ using K
  case total =>
    intro t tk
    obtain ⟨⟨m,mw,ft⟩,ca,p,pt⟩ := (data t).mp tk
    let tf := fn0_function_l k ft
    obtain ⟨y,yf,rc⟩ := ZF.fseq_compose_l K W lifted.map.1.1 tf
    obtain ⟨i,u,cp⟩ := tf.1.1 p pt
    have im := tf.input_mem_of_pairMember (show Rd_entry_d i u t from ⟨p,cp,pt⟩)
    obtain ⟨_,_,p',_,py⟩ := yf.2.2 i im
    have yd := (dom y).mpr ⟨⟨m,mw,fn0_of_function_l k yf⟩,
      (steel_aligned_finite_candidate Z W e hw inh old lifted (fun _ h => h) fx mw ft rc).mp ca,p',py⟩
    obtain ⟨a,_,ya⟩ := labels.function.2.1 y yd
    exact ⟨a,y,rc,ya⟩
  case unique =>
    rintro t _ a b ⟨y,ry,ya⟩ ⟨y',ry',yb⟩
    obtain rfl := Fseq_recode_d.unique_l K W.1 ry ry'
    exact (fn0_function_l k labels.function).1.2 y a b ya yb
  case bound => exact fun _ _ _ h => h.elim fun _ hy => rank hy.2
  refine ⟨K₀,H,data,fn0_of_function_l k hf,?_,?_⟩
  · intro t a n l u ta ft sc nu
    obtain ⟨y,rc,ya⟩ := ((read t a).mp ta).2
    have fy := rc.function_l K W lifted.map.1.1 (fn0_function_l k ft)
    obtain ⟨v,_,uv⟩ := lifted.map.1.1.2.2 u (ft.bound_l nu).2
    exact (bound uv).mpr (labels.labels y a n l v ya (fn0_of_function_l k fy) sc ((rc.2 n v).mpr ⟨u,nu,uv⟩))
  · intro t t' a b n m l h u v ta tb ft ft' sl sh nu mv tt nm
    obtain ⟨y,ry,ya⟩ := ((read t a).mp ta).2
    obtain ⟨y',ry',yb⟩ := ((read t' b).mp tb).2
    have fy := ry.function_l K W lifted.map.1.1 (fn0_function_l k ft)
    have fy' := ry'.function_l K W lifted.map.1.1 (fn0_function_l k ft')
    obtain ⟨u',_,uu⟩ := lifted.map.1.1.2.2 u (ft.bound_l nu).2
    obtain ⟨v',_,vv⟩ := lifted.map.1.1.2.2 v (ft'.bound_l mv).2
    have step := labels.step y y' a b n m l h u' v' ya yb (fn0_of_function_l k fy) (fn0_of_function_l k fy') sl sh
      ((ry.2 n u').mpr ⟨u,nu,uu⟩) ((ry'.2 m v').mpr ⟨v,mv,vv⟩) (ry.mono_l K ry' tt) nm
    obtain ⟨⟨h',hw',tf⟩,ca,_⟩ := (data t').mp (hf.input_mem_of_pairMember tb)
    have eq := (fn0_function_l k tf).2.1.eq W.1 (fn0_function_l k ft').2.1
    subst h'
    obtain ⟨o,_,ow⟩ := wN.1.1
    obtain ⟨p,cp⟩ := K.total t' o
    obtainₛ j,one := ⟪{p}⟫
    have ready : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) (e.map U₀) j (e.map w) x t' m v o :=
      ⟨ow,⟨p,cp,(one p).mpr rfl⟩,h,hw',sh,ft',mv,ca⟩
    have nu' : Rd_entry_d n u t' := nu.elim fun p hp => ⟨p,hp.1,tt p hp.2⟩
    have mw := wN.transitive k h hw' m sh.predecessor_mem
    exact (steel_aligned_loaded_step Z W e hw inh old new lifted (fun _ e => e) fx ready nu'
      (((wN.isOrdinal k).mem mw).transitive.memberSubset nm) uu vv
      (hf.output_mem_of_pairMember ta) (hf.output_mem_of_pairMember tb)).mpr step

#print axioms steel_rejected_raw_catalog
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
