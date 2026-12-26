import UltimateL_WoodinSteelAlignedThreads

/-! Candidate truth on a new real and a new tower, comparing raw checked
rows with the corresponding genuinely generated measures. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem steel_aligned_finite_candidate {w P Q T κ θ U₀ C J : M.Domain} {V U' J' π x n t t' : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (hn : N.mem n (e.map w)) (ft : Fn0_d n V t) (rec : Fseq_recode_d K π t t') :
    Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ↔
      Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t' := by
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  have xf := fn0_function_l k fx
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l K W wN xf hn
  obtain ⟨l,t₀,lw,t₀f,rfl,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN hn
    (fn0_function_l k (ft.mono_target_l sub))
  obtain ⟨l',s₀,_,_,ll,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN hn sf
  have eq := e.inj ll
  subst l'
  have cut₁ := rq_candidate_cut_l W (T:=e.map T) (Q:=e.map Q) (P:=e.map P) ft (fun _ h => h)
    ((wN.isOrdinal k).mem hn) xf.1 sf cut
  have ft' := rec.function_l K W lifted.map.1.1 (fn0_function_l k (ft.mono_target_l sub))
  have cut₂ := rq_candidate_cut_l W (T:=e.map T) (Q:=e.map Q) (P:=e.map P) (fn0_of_function_l k ft')
    (fun _ h => h) ((wN.isOrdinal k).mem hn) xf.1 sf cut
  have ft₀ := fn0_of_function_l (ZF.modelsKP Z) t₀f
  exact cut₁.trans ((steel_checked_finite_candidate Z W e.map e.inj e.full hw inh lw ft₀ old).symm.trans
    ((rq_candidate_image_l Z W e.map e.inj e.full hw wN lw ft₀ old lifted rec).trans cut₂.symm))

include Z W in
theorem steel_aligned_omega_candidate {w P Q T κ θ U₀ C J : M.Domain} {V U' J' π x t t' : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (ft : Fn0_d (e.map w) V t) (rec : Fseq_recode_d K π t t') :
    Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ↔
      Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t' := by
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  let Cand a := Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x a
  have char {D g : N.Domain} (fg : N.IsSetFunctionFromTo K g (e.map w) D) :
      Cand g ↔ ∀ n, N.mem n (e.map w) → ∀ s, N.IsSetFunctionFromTo K s n D →
        N.MemberSubset s g → Cand s := by
    obtain ⟨L,words⟩ := ZF.fseq_space_exists_l K W wN D
    obtain ⟨A,_,nodes,paths⟩ := rq_candidates_l W (P:=e.map P) (Q:=e.map Q) (D:=e.map T) (x:=x) wN words
    refine (paths g (fn0_of_function_l k fg)).symm.trans ⟨?_,?_⟩
    · intro branch n hn s sf sg
      exact ((nodes s).mp (branch s ((words s).mpr ⟨n,hn,sf⟩) sg)).2
    · intro pass s sl sg
      obtain ⟨n,hn,sf⟩ := (words s).mp sl
      exact (nodes s).mpr ⟨sl,pass n hn s sf sg⟩
  have raw := fn0_function_l k ft
  have lift := rec.function_l K W lifted.map.1.1 (fn0_function_l k (ft.mono_target_l sub))
  refine (char raw).trans (Iff.trans ⟨?_,?_⟩ (char lift).symm)
  · intro pass n hn a fa at'
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l K W wN raw hn
    have st := (ds_restrict_iff_l K sf raw.1).mp cut
    have sn := fn0_of_function_l k sf
    obtain ⟨b,bf,rb⟩ := ZF.fseq_compose_l K W lifted.map.1.1 (fn0_function_l k (sn.mono_target_l sub))
    have eq := ((ds_restrict_iff_l K bf lift.1).mpr (rb.mono_l K rec st)).eq W.1
      ((ds_restrict_iff_l K fa lift.1).mpr at')
    exact eq ▸ (steel_aligned_finite_candidate Z W e hw inh old lifted sub fx hn sn rb).mp (pass n hn s sf st)
  · intro pass n hn s sf st
    have sn := fn0_of_function_l k sf
    obtain ⟨b,bf,rb⟩ := ZF.fseq_compose_l K W lifted.map.1.1 (fn0_function_l k (sn.mono_target_l sub))
    exact (steel_aligned_finite_candidate Z W e hw inh old lifted sub fx hn sn rb).mpr
      (pass n hn b bf (rb.mono_l K rec st))

include W in
/-- Restrict the actual lifted alphabet bijection to the selected
ambient subpool. Its range and its inverse are sets in the ambient
model even when the subpool is not native. -/
theorem steel_slice_aligned_rows {A B π V : N.Domain}
    (bij : N.IsSetBijectionFromTo K π A B) (sub : N.MemberSubset V A) :
    ∃ V' r, N.MemberSubset V' B ∧ N.IsSetBijectionFromTo K r V V' ∧
      ∀ u v, Rd_entry_d u v r ↔ N.mem u V ∧ Rd_entry_d u v π := by
  obtainₛ V', image := ⟪v ∈ B | ∃ u ∈ V, rd_entry0_sat_l(u,v,π)⟫
  obtainₛ r, rf, graph := ⟪u ∈ V ↦ v ∈ V' | rd_entry0_sat_l(u,v,π)⟫ using K
  case total => intro u hu; obtain ⟨v,_,uv⟩ := bij.1.1.2.2 u (sub u hu); exact ⟨v,uv⟩
  case unique => intro u _ v v' h h'; exact bij.1.1.1.2 u v v' h h'
  case bound => intro u v hu uv; exact (image v).mpr ⟨bij.1.1.output_mem_of_pairMember uv,u,hu,uv⟩
  refine ⟨V',r,fun v hv => ((image v).mp hv).1,⟨⟨rf,?_⟩,?_⟩,graph⟩
  · intro u v b ub vb
    exact bij.1.2 u v b ((graph u b).mp ub).2 ((graph v b).mp vb).2
  · intro v hv
    obtain ⟨_,u,hu,uv⟩ := (image v).mp hv
    exact ⟨u,hu,(graph u v).mpr ⟨hu,uv⟩⟩

include Z W in
/-- A single reindexed subpool works simultaneously for the measured
projection on every real.  Neither the chosen subpool nor the candidate
tower nor the real needs to be in the native model. -/
theorem steel_aligned_measured_projection (CN : N.Models ZFC)
    {w P κ θ U₀ C J : M.Domain} {V U' J' π : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) :
    ∃ V' r, N.MemberSubset V' U' ∧ N.IsSetBijectionFromTo K r V V' ∧
      (∀ u v, Rd_entry_d u v r ↔ N.mem u V ∧ Rd_entry_d u v π) ∧
      ∀ (Q T : M.Domain) (x : N.Domain), Fn0_d (e.map w) (e.map w) x →
        (Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) V x ↔
          Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) V' x) := by
  let k := ZF.modelsKP W
  obtain ⟨V',r,incl,rb,edges⟩ := steel_slice_aligned_rows W lifted.map sub
  obtainₛ inv, ib, inverse := ⟪invₛ(r)⟫ via rb
  refine ⟨V',r,incl,rb,edges,?_⟩
  intro Q T x fx
  let Cand t := Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t
  have spec (D : N.Domain) : Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) D x ↔
      ∃ t, Fn0_d (e.map w) D t ∧ Cand t ∧ Rq_thread_complete_d (e.map w) (e.map P) t := by
    constructor
    · rintro ⟨t,ft,sect,coh,cc⟩
      exact ⟨t,ft,⟨fun n _ nt => sect n (ft.bound_l nt).1,coh⟩,cc⟩
    · rintro ⟨t,ft,ca,cc⟩
      refine ⟨t,ft,fun n nw => ?_,ca.2,cc⟩
      obtain ⟨u,_,nu⟩ := ft.2.1 n nw
      exact ca.1 n u nu
  have global {t t'} (ft : Fn0_d (e.map w) V t)
      (rec : Fseq_recode_d K r t t') : Fseq_recode_d K π t t' := by
    refine ⟨rec.1,fun n v => (rec.2 n v).trans ?_⟩
    exact exists_congr fun u => and_congr_right fun nu => (edges u v).trans
      ⟨And.right,fun uv => ⟨(ft.bound_l nu).2,uv⟩⟩
  refine (spec V).trans (Iff.trans ⟨?_,?_⟩ (spec V').symm)
  · rintro ⟨t,ft,ca,cc⟩
    obtain ⟨t',ft',rec⟩ := ZF.fseq_compose_l K W rb.1.1 (fn0_function_l k ft)
    have rc := global ft rec
    exact ⟨t',fn0_of_function_l k ft',(steel_aligned_omega_candidate Z W e hw inh old lifted sub fx ft rc).mp ca,
      (steel_aligned_threads_iff W Z e CN old lifted sub ft rc).mp cc⟩
  · rintro ⟨t',ft',ca,cc⟩
    obtain ⟨t,ft,back⟩ := ZF.fseq_compose_l K W ib.1.1 (fn0_function_l k ft')
    have recBack : Fseq_recode_d K r t t' := by
      refine ⟨(fn0_function_l k ft').1.1,fun n v => ⟨?_,?_⟩⟩
      · intro nv
        obtain ⟨u,_,vu⟩ := ib.1.1.2.2 v (ft'.bound_l nv).2
        exact ⟨u,(back.2 n u).mpr ⟨v,nv,vu⟩,(inverse v u).mp vu⟩
      · rintro ⟨u,nu,uv⟩
        obtain ⟨v',nv',v'u⟩ := (back.2 n u).mp nu
        exact rb.1.1.1.2 u v' v ((inverse v' u).mp v'u) uv ▸ nv'
    have fn := fn0_of_function_l k ft
    have rc := global fn recBack
    exact ⟨t,fn,(steel_aligned_omega_candidate Z W e hw inh old lifted sub fx fn rc).mpr ca,
      (steel_aligned_threads_iff W Z e CN old lifted sub fn rc).mpr cc⟩

#print axioms steel_aligned_measured_projection
#print axioms steel_slice_aligned_rows
#print axioms steel_aligned_finite_candidate
#print axioms steel_aligned_omega_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
