import UltimateL_WoodinSteelCheckedCandidate
import UltimateL_WoodinSteelCheckedDescent

/-! Mixed tests: the selected subpool and its word numbering live in
the ambient model only. The candidate and descent tests are read in the
native model. No assumption places the subpool or the numbering there. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)

/-- The word itself is native; membership of each copied row in the
selected pointwise image, and the word number, are checked outside. -/
def SteelMixedReady (w P Q T s U₀ k : M.Domain) (V idx : N.Domain)
    (t n U : M.Domain) (i : N.Domain) : Prop :=
  N.mem i (e k) ∧ Rd_entry_d (e t) i idx ∧ ∃ l, M.mem l k ∧ M.SuccessorOf l n ∧
    Fn0_d l U₀ t ∧ Fn0_d (e l) V (e t) ∧ Rd_entry_d n U t ∧ Rq_candidate_d w P Q T s t

include Z W inj full in
theorem steel_mixed_ready_iff {w P Q T s U₀ k θ C J : M.Domain} {V idx : N.Domain}
    (hw : M.IsOmega w) (kw : M.mem k w) (inh : ∃ x, M.mem x P)
    (charts : Rq_pool_quotients_d Z w P θ U₀ C J) (sub : N.MemberSubset V (e U₀))
    (t n U i : N.Domain) :
    Rq_ready_d (e w) (e P) (e Q) (e T) V idx (e k) (e s) t n U i ↔
      ∃ t₀ n₀ u₀, e t₀ = t ∧ e n₀ = n ∧ e u₀ = U ∧
        SteelMixedReady e w P Q T s U₀ k V idx t₀ n₀ u₀ i := by
  let K := ZF.modelsKP Z
  let K' := ZF.modelsKP W
  have mem {a b} := image_member_l e inj full (a:=a) (b:=b)
  have suc {a b} := image_successor_iff_l K W.1 e inj full (a:=a) (b:=b)
  have edge := image_entry_iff_l e inj full (KP.exists_pair K) W.1
  have ow := image_omega_kp_l e inj full Z K' hw
  have small h (hk : M.mem h k) := hw.transitive K k kw h hk
  constructor
  · rintro ⟨ik,ti,l,lk,su,ft,nu,cand⟩
    obtain ⟨l₀,l₀k,rfl⟩ := (full k l).mp lk
    obtain ⟨l',t₀,_,f₀,el,rfl⟩ := image_finite_function_pull_l Z W e inj full hw ow
      (mem.mpr (small l₀ l₀k)) (fn0_function_l K' (ft.mono_target_l sub))
    have eq := inj el
    subst l'
    obtain ⟨n₀,u₀,nu₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e inj full nu
    have tf := fn0_of_function_l K f₀
    exact ⟨t₀,n₀,u₀,rfl,rfl,rfl,ik,ti,l₀,l₀k,suc.mpr su,tf,ft,nu₀,
      (steel_checked_finite_candidate Z W e inj full hw inh (small l₀ l₀k) tf charts).mpr cand⟩
  · rintro ⟨t,n,U,rfl,rfl,rfl,ik,ti,l,lk,su,ft,fv,nu,cand⟩
    exact ⟨ik,ti,e l,mem.mpr lk,suc.mp su,fv,(edge n U t).mp nu,
      (steel_checked_finite_candidate Z W e inj full hw inh (small l lk) ft charts).mp cand⟩

private theorem bound_at {A C J u c X G δ q a : M.Domain} (fn : Fn0_d A C J)
    (uc : Rd_entry_d u c J) (cd : Rd_quad_d c X G δ q) :
    Rq_label_bound_d J u a ↔ M.mem a δ := by
  refine ⟨?_,fun h => ⟨c,X,G,δ,q,uc,cd,h⟩⟩
  rintro ⟨c',_,_,_,_,uc',cd',h⟩
  have eq := fn.2.2 u (fn.bound_l uc).1 c' (fn.bound_l uc').2 c (fn.bound_l uc).2 uc' uc
  subst c'
  exact (cd'.unique_l cd).2.2.1 ▸ h

include Z W inj full in
private theorem bound_read {w P θ U₀ C J u : M.Domain}
    (charts : Rq_pool_quotients_d Z w P θ U₀ C J) (hu : M.mem u U₀) (a : M.Domain) :
    Rq_label_bound_d J u a ↔ Rq_label_bound_d (e J) (e u) (e a) := by
  obtain ⟨c,_,uc⟩ := charts.function.2.1 u hu
  obtain ⟨_,X,G,δ,q,_,cd,_,_,_⟩ := charts.row u c uc
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have code : Rd_quad_d (e c) (e X) (e G) (e δ) (e q) := by
    obtain ⟨p,hp,s,hs,cz⟩ := cd
    exact ⟨e p,image_kpair_l e full hp,e s,image_kpair_l e full hs,image_kpair_l e full cz⟩
  have f := (rq_fn_image_l Z W e inj full U₀ C J).mp charts.function
  exact (bound_at charts.function uc cd).trans
    ((image_member_l e inj full).symm.trans (bound_at f ((edge u c J).mp uc) code).symm)

def SteelMixedChecks (w P Q T s U₀ θ J k : M.Domain) (V idx f : N.Domain) : Prop :=
  (∀ t n U i, SteelMixedReady e w P Q T s U₀ k V idx t n U i → ∀ a,
    Rd_entry_d i (e a) f → Rq_label_bound_d J U a) ∧
  ∀ t t' n m U U' i j, SteelMixedReady e w P Q T s U₀ k V idx t n U i →
    SteelMixedReady e w P Q T s U₀ k V idx t' m U' j → M.SuccessorOf m n → M.MemberSubset t t' →
    ∀ a b, Rd_entry_d i (e a) f → Rd_entry_d j (e b) f → Rq_label_step_d θ J U U' a b

include Z W inj full in
/-- For an arbitrary ambient candidate subpool, use the literal native table
and only native quotient computations to evaluate every finite gate. The
numbering and the assignment of labels need not be checked ground objects. -/
theorem steel_mixed_finite_checks {w P Q T s U₀ k θ C J Λ : M.Domain} {V idx f : N.Domain}
    (hw : M.IsOmega w) (kw : M.mem k w) (inh : ∃ x, M.mem x P)
    (charts : Rq_pool_quotients_d Z w P θ U₀ C J) (sub : N.MemberSubset V (e U₀))
    (vals : ∀ i z, Rd_entry_d i z f → N.mem z (e Λ)) :
    Rq_checks_d (e w) (e P) (e Q) (e T) V idx (e θ) (e J) (e k) (e s) f ↔
      SteelMixedChecks e w P Q T s U₀ θ J k V idx f := by
  let K := ZF.modelsKP Z
  have ready := steel_mixed_ready_iff Z W e inj full (Q:=Q) (T:=T) (s:=s) (idx:=idx) hw kw inh charts sub
  have suc {a b} := image_successor_iff_l K W.1 e inj full (a:=a) (b:=b)
  have st {a b} := image_subset_iff_l e inj full (a:=a) (b:=b)
  have up {t n U i} (r : SteelMixedReady e w P Q T s U₀ k V idx t n U i) :=
    (ready (e t) (e n) (e U) i).mpr ⟨t,n,U,rfl,rfl,rfl,r⟩
  have bnd {t n U i} (r : SteelMixedReady e w P Q T s U₀ k V idx t n U i) (a : M.Domain) :
      Rq_label_bound_d J U a ↔ Rq_label_bound_d (e J) (e U) (e a) := by
    obtain ⟨_,_,_,_,_,ft,_,nu,_⟩ := r
    exact bound_read Z W e inj full charts (ft.bound_l nu).2 a
  have line {t t' n m U U' i j} (r : SteelMixedReady e w P Q T s U₀ k V idx t n U i)
      (r' : SteelMixedReady e w P Q T s U₀ k V idx t' m U' j)
      (succ : M.SuccessorOf m n) (a b : M.Domain) :
      Rq_label_step_d θ J U U' a b ↔ Rq_label_step_d (e θ) (e J) (e U) (e U') (e a) (e b) := by
    obtain ⟨_,_,_,_,_,ft,_,nu,ca⟩ := r
    obtain ⟨_,_,_,_,_,ft',_,mv,ca'⟩ := r'
    obtain ⟨_,X,_,_,_,uc,cx,xx,_,_⟩ := charts.at_l Z (ft.bound_l nu).2 ca nu (fn0_function_l K ft).1.2
    obtain ⟨_,Y,_,_,_,vd,dy,yy,_,_⟩ := charts.at_l Z (ft'.bound_l mv).2 ca' mv (fn0_function_l K ft').1.2
    exact steel_checked_table_step Z W e inj full charts.function uc vd cx dy xx yy
      (fun h hn => (succ h).mpr (.inl hn)) a b
  constructor
  · intro h
    exact ⟨fun _ _ _ _ r a ia => (bnd r a).mpr (h.1 _ _ _ _ (up r) _ ia),
      fun _ _ _ _ _ _ _ _ r r' b tt a a' ia ja => (line r r' b a a').mpr
        (h.2 _ _ _ _ _ _ _ _ (up r) (up r') (suc.mp b) (st.mpr tt) _ _ ia ja)⟩
  · intro h
    constructor
    · intro t n U i r a ia
      obtain ⟨t,n,U,rfl,rfl,rfl,r₀⟩ := (ready _ _ _ _).mp r
      obtain ⟨a,_,rfl⟩ := (full Λ a).mp (vals i a ia)
      exact (bnd r₀ a).mp (h.1 _ _ _ _ r₀ a ia)
    · intro t t' n m U U' i j r r' b tt a a' ia ja
      obtain ⟨t,n,U,rfl,rfl,rfl,r₀⟩ := (ready _ _ _ _).mp r
      obtain ⟨t',m,U',rfl,rfl,rfl,r₁⟩ := (ready _ _ _ _).mp r'
      obtain ⟨a,_,rfl⟩ := (full Λ a).mp (vals i a ia)
      obtain ⟨a',_,rfl⟩ := (full Λ a').mp (vals j a' ja)
      exact (line r₀ r₁ (suc.mpr b) a a').mp
        (h.2 _ _ _ _ _ _ _ _ r₀ r₁ (suc.mpr b) (st.mp tt) _ _ ia ja)

#print axioms steel_mixed_ready_iff
#print axioms steel_mixed_finite_checks
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
