import UltimateL_WoodinSteelAlignedChecks
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement

/-! Coverage of the mixed negative test in any aligned model satisfying
the explicit local cardinal budgets, without assuming completeness of
the copied raw pool or putting the selected subpool in the native model. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private theorem slice_checks {w P Q T V i θ J k x f J₀ : N.Domain} (res : N.IsRestrictionOf K J₀ J V) :
    Rq_checks_d w P Q T V i θ J k x f ↔ Rq_checks_d w P Q T V i θ J₀ k x f := by
  have side {t n u j} (r : Rq_ready_d w P Q T V i k x t n u j) : N.mem u V := by
    obtain ⟨_,_,_,_,_,ft,nu,_⟩ := r
    exact (ft.bound_l nu).2
  have bound {u a} (hu : N.mem u V) : Rq_label_bound_d J u a ↔ Rq_label_bound_d J₀ u a := by
    constructor
    · rintro ⟨c,X,A,δ,q,uc,h⟩
      exact ⟨c,X,A,δ,q,(res.2 _ _).mpr ⟨hu,uc⟩,h⟩
    · rintro ⟨c,X,A,δ,q,uc,h⟩
      exact ⟨c,X,A,δ,q,((res.2 _ _).mp uc).2,h⟩
  have step {u v a b} (hu : N.mem u V) (hv : N.mem v V) :
      Rq_label_step_d θ J u v a b ↔ Rq_label_step_d θ J₀ u v a b := by
    constructor
    · rintro ⟨c,d,X,Y,A,B,δ,γ,q,r,t,z,uc,vd,h⟩
      exact ⟨c,d,X,Y,A,B,δ,γ,q,r,t,z,(res.2 _ _).mpr ⟨hu,uc⟩,(res.2 _ _).mpr ⟨hv,vd⟩,h⟩
    · rintro ⟨c,d,X,Y,A,B,δ,γ,q,r,t,z,uc,vd,h⟩
      exact ⟨c,d,X,Y,A,B,δ,γ,q,r,t,z,((res.2 _ _).mp uc).2,((res.2 _ _).mp vd).2,h⟩
  constructor
  · intro h
    exact ⟨fun _ _ _ _ r _ ia => (bound (side r)).mp (h.1 _ _ _ _ r _ ia),
      fun _ _ _ _ _ _ _ _ r s su inc _ _ ia jb =>
        (step (side r) (side s)).mp (h.2 _ _ _ _ _ _ _ _ r s su inc _ _ ia jb)⟩
  · intro h
    exact ⟨fun _ _ _ _ r _ ia => (bound (side r)).mpr (h.1 _ _ _ _ r _ ia),
      fun _ _ _ _ _ _ _ _ r s su inc _ _ ia jb =>
        (step (side r) (side s)).mpr (h.2 _ _ _ _ _ _ _ _ r s su inc _ _ ia jb)⟩

include Z W in
theorem steel_complete_aligned_pool {w P κ θ U₀ C J : M.Domain} {U' J' π : N.Domain}
    (hw : M.IsOmega w) (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π) :
    Rq_complete_pool_d (e.map w) (e.map P) (e.map κ) U' := by
  intro V hV
  obtain ⟨u,hu,uv⟩ := lifted.map.2 V hV
  obtain ⟨U,uU,rfl⟩ := (e.full U₀ u).mp hu
  obtain ⟨c,_,uc⟩ := old.function.2.1 U uU
  obtain ⟨n,X,A,δ,q,nw,cc,xx,_,_⟩ := old.row U c uc
  obtain ⟨_,_,_,_,_,ultra,complete,_⟩ := lifted.read U c X A δ q V uc cc uv
  have wn := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  exact ⟨e.map n,e.map X,e.mem.mpr nw,rq_words_image_l Z W e.map e.inj e.full hw wn nw xx,ultra,complete⟩

include Z W in
theorem steel_native_label_range_copies {J Λ : M.Domain}
    (range : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ) :
    ∀ U a, Rq_label_bound_d (e.map J) U a → N.mem a (e.map Λ) := by
  rintro u a ⟨c,X,A,δ,q,uc,cc,ha⟩
  obtain ⟨U,c₀,uc₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full uc
  obtain ⟨p,hp,s,hs,zz⟩ := cc
  obtain ⟨X₀,s₀,zz₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full zz
  obtain ⟨A₀,p₀,hs₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full hs
  obtain ⟨δ₀,q₀,hp₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full hp
  obtain ⟨a₀,ad,rfl⟩ := (e.full δ₀ a).mp ha
  exact e.mem.mpr (range U a₀ ⟨c₀,X₀,A₀,δ₀,q₀,uc₀,⟨p₀,hp₀,s₀,hs₀,zz₀⟩,ad⟩)

include Z W in
/-- Exact negative coverage. Cardinal hypotheses refer to the raw selected
pool, not to a supplied lifted countable pool nor to a presumed complement. -/
theorem steel_mixed_checks_exact (CN : N.Models ZFC) {w P Q T κ θ U₀ C J Λ : M.Domain}
    {V U' C' J' π L idx D τ Y H z : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P)
    (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (new : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) U' C' J')
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀))
    (small : N.CardinalLessOrEqual K V (e.map w)) (power : N.IsPowerSetOf D (e.map w))
    (size : N.CardinalLessOrEqual K D τ) (oκ : N.IsOrdinal (e.map κ))
    (τκ : N.mem τ (e.map κ)) (wκ : N.mem (e.map w) (e.map κ))
    (pair : N.IsCartesianProduct K Y V (e.map P)) (space : Fseq_space_d K (e.map w) Y H)
    (oθ : N.IsOrdinal (e.map θ)) (bound : ¬ N.CardinalLessOrEqual K (e.map θ) H)
    (words : Fseq_space_d K (e.map w) V L) (ix : N.IsSetInjectionFromTo K idx L (e.map w))
    (zΛ : N.mem z (e.map Λ)) (range : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ)
    (x : N.Domain) (fx : Fn0_d (e.map w) (e.map w) x) :
    (∃ f, Fn0_d (e.map w) (e.map Λ) f ∧ Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T)
      V idx (e.map θ) (e.map J) (e.map w) x f) ↔
      ¬ Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) V x := by
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  obtain ⟨V',r,incl,rb,edges,measured⟩ := steel_aligned_measured_projection Z W e CN hw inh old lifted sub
  obtainₛ inv, ib, _ := ⟪invₛ(r)⟫ via rb
  let idN := FullMap.identity N
  obtain ⟨L',i',ws',ix',numbers⟩ := rq_reindex_words_l W W id idN.inj idN.full wN wN words ix rb
  have nums t j : Rd_entry_d t j i' ↔ ∃ p, Rd_entry_d p j idx ∧ Fseq_recode_d K r p t := by
    refine (numbers t j).trans ⟨?_,?_⟩
    · rintro ⟨p,h,ph,eq,rec⟩
      exact ⟨p,eq ▸ ph,rec⟩
    · rintro ⟨p,pj,rc⟩
      exact ⟨p,j,pj,rfl,rc⟩
  obtain ⟨J₀,res⟩ := ZF.exists_restriction W K J' V'
  have new₀ : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) V' C' J₀ :=
    ⟨fn0_of_function_l k (res.isSetFunctionFromTo (fn0_function_l k new.function) incl),
      fun u c uc => new.row u c ((res.2 u c).mp uc).2⟩
  have range₀ {u a} (h : Rq_label_bound_d J₀ u a) : N.mem a (e.map Λ) := by
    obtain ⟨c,X,A,δ,q,uc,cc,ha⟩ := h
    obtain ⟨hv,entry⟩ := (res.2 _ _).mp uc
    obtain ⟨u₀,hu,uv⟩ := rb.2 u hv
    exact steel_native_label_range_copies Z W e range u₀ a ((steel_aligned_label_bound Z W e old new lifted (sub _ hu) ((edges _ _).mp uv).2).mpr
      ⟨c,X,A,δ,q,entry,cc,ha⟩)
  obtainₛ Y',pr := ⟪V' × (e.map P)⟫ using K
  obtain ⟨H',sp⟩ := ZF.fseq_space_exists_l K W wN Y'
  obtainₛ idP, iid := ⟪idₛ(e.map P)⟫ using K
  obtain ⟨to,ti⟩ := ZF.exists_cartesianProductInjection W K pr pair ib.1 iid.1
  obtain ⟨from',fi⟩ := ZF.exists_cartesianProductInjection W K pair pr rb.1 iid.1
  obtain ⟨equiv,pb⟩ := ZF.equinumerous_of_cardinalLessOrEqual W K ⟨to,ti⟩ ⟨from',fi⟩
  obtain ⟨_,sb,_,_⟩ := ZF.fseq_recode_l K W wN sp space pb
  have size' : ¬ N.CardinalLessOrEqual K (e.map θ) H' := fun ⟨_,bad⟩ => bound (ZF.exists_compositionInjection W K bad sb.1)
  obtain ⟨_,si⟩ := small
  have sm := ZF.exists_compositionInjection W K ib.1 si
  have acc {f} (ff : Fn0_d (e.map w) (e.map Λ) f) :=
    (steel_aligned_checks Z W e (Q:=Q) (T:=T) hw inh old new lifted sub rb edges words ix.1 nums fx ff).trans (slice_checks W res)
  refine (exists_congr fun f => and_congr_right fun ff => acc (f:=f) ff).trans ?_
  exact (rq_checks_exact_l W CN wN sm power size oκ τκ wκ (fun u hu => steel_complete_aligned_pool Z W e hw old lifted u (incl u hu))
    pr sp oθ size' new₀ ws' ix' zΛ (fun _ _ h => range₀ h)).trans (not_congr (measured Q T x fx)).symm

#print axioms steel_mixed_checks_exact
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
