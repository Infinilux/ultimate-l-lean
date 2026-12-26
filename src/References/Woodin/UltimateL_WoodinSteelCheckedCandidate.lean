import UltimateL_WoodinSteelCheckedCoherence

/-! The native candidate test on literal copied rows. A copied catalog
need not be a complete ambient pool. Its checked concentration tests
still agree, and its row coherence is the raw checked pushforward. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z W inj full in
theorem steel_checked_finite_concentration {w n P Q T s t : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) :
    (∃ E, Td_section_test_d w P Q T s t n E) ↔
      ∃ E, Td_section_test_d (e w) (e P) (e Q) (e T) (e s) (e t) (e n) E := by
  let K := ZF.modelsKP Z
  let K' := ZF.modelsKP W
  have wN := image_omega_kp_l e inj full Z K' hw
  have mem {a b} := image_member_l e inj full (a:=a) (b:=b)
  have sub {a b} := image_subset_iff_l e inj full (a:=a) (b:=b)
  have edge := image_entry_iff_l e inj full (KP.exists_pair K) W.1
  constructor
  · rintro ⟨E,U,X,r,nU,EU,xx,fr,rs,sec⟩
    exact ⟨e E,e U,e X,e r,(edge n U t).mp nU,mem.mpr EU,rq_words_image_l Z W e inj full hw wN nw xx,
      (rq_fn_image_l Z W e inj full n w r).mp fr,sub.mpr rs,
      rq_tag_section_image_l Z W e inj full (fn0_function_l K fr).1.1 xx sec⟩
  · rintro ⟨E,U,Y,r,nU,EU,yy,fr,rs,sec⟩
    obtain ⟨i,U₀,iu,eq,rfl⟩ := image_entry_pull_l K W.1 e inj full nU
    have same_n : i = n := inj eq
    subst i
    obtain ⟨m,r₀,_,rf,mn,rfl⟩ := image_finite_function_pull_l Z W e inj full hw wN (mem.mpr nw)
      (fn0_function_l K' fr)
    have same_m : m = n := inj mn
    subst m
    obtain ⟨X,sx⟩ := ZF.exists_functionSpace Z I n P
    have xx := (rq_words_l Z).mpr sx
    have xN := rq_words_image_l Z W e inj full hw wN nw xx
    obtain rfl := W.1.eq_of_same_members Y (e X) (fun v => (yy v).trans (xN v).symm)
    obtain ⟨E₀,sec₀⟩ := rq_tag_section_l Z n Q X T r₀
    have sec' := rq_tag_section_image_l Z W e inj full rf.1.1 xx sec₀
    have same := W.1.eq_of_same_members E (e E₀) fun v => (sec v).trans (sec' v).symm
    exact ⟨E₀,U₀,X,r₀,iu,mem.mp (same ▸ EU),xx,fn0_of_function_l K rf,sub.mp rs,sec₀⟩

include Z W inj full in
/-- Full finite candidate truth for the native table on checked data,
using no complete measure, lifted table, or powerset equality in N. -/
theorem steel_checked_finite_candidate {w P Q T s t l θ U_t C J : M.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (lw : M.mem l w) (ft : Fn0_d l U_t t)
    (charts : Rq_pool_quotients_d Z w P θ U_t C J) :
    Rq_candidate_d w P Q T s t ↔ Rq_candidate_d (e w) (e P) (e Q) (e T) (e s) (e t) := by
  let K := ZF.modelsKP Z
  have edge := image_entry_iff_l e inj full (KP.exists_pair K) W.1
  have nw {n U} (nu : Rd_entry_d n U t) := hw.transitive K l lw n (ft.bound_l nu).1
  have conc {n U} (nu : Rd_entry_d n U t) := steel_checked_finite_concentration Z W e inj full
    (P:=P) (Q:=Q) (T:=T) (s:=s) (t:=t) hw (nw nu)
  have coh (c : ∀ n U, Rd_entry_d n U t → ∃ E, Td_section_test_d w P Q T s t n E)
      {n m U V} (nu : Rd_entry_d n U t) (mv : Rd_entry_d m V t) (nm : M.MemberSubset n m) :
      Rq_project_at_d P n m U V ↔ Rq_project_at_d (e P) (e n) (e m) (e U) (e V) := by
    obtain ⟨_,X,_,_,_,_,_,xx,u,_⟩ := charts.at_section_l Z (ft.bound_l nu).2 (c n U nu) nu (fn0_function_l K ft).1.2
    exact steel_checked_prefix_coherence Z W e inj full hw (nw nu) (nw mv) nm inh
      (fun A au v va => (xx v).mp (u.1.1 A au v va))
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro n U nu
      obtain ⟨i,V,iv,rfl,rfl⟩ := image_entry_pull_l K W.1 e inj full nu
      exact (conc iv).mp (h.1 i V iv)
    · intro n m U V nu mv nm
      obtain ⟨i,A,ia,rfl,rfl⟩ := image_entry_pull_l K W.1 e inj full nu
      obtain ⟨j,B,jb,rfl,rfl⟩ := image_entry_pull_l K W.1 e inj full mv
      have ij := (image_subset_iff_l e inj full).mp nm
      exact (coh h.1 ia jb ij).mp (h.2 i j A B ia jb ij)
  · intro h
    have c (n U : M.Domain) (nu : Rd_entry_d n U t) := (conc nu).mpr (h.1 (e n) (e U) ((edge n U t).mp nu))
    refine ⟨c,fun n m U V nu mv nm => (coh c nu mv nm).mpr
      (h.2 _ _ _ _ ((edge n U t).mp nu) ((edge m V t).mp mv) ((image_subset_iff_l e inj full).mpr nm))⟩

#print axioms steel_checked_finite_concentration
#print axioms steel_checked_finite_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
