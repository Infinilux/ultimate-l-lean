import UltimateL_WoodinSteelMixedStableTree

/-! Even for a new infinite real and an ambient enumeration, a loaded
finite candidate and the part of the real which it tests come from the
native domain. This does not try to pull the whole real back. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem steel_loaded_native_prefix {w P Q T U₀ θ C J : M.Domain} {V idx x t n u i : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (r : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t n u i) :
    ∃ t₀ n₀ u₀ l s, e.map t₀ = t ∧ e.map n₀ = n ∧ e.map u₀ = u ∧ M.mem l w ∧
      M.SuccessorOf l n₀ ∧ Fn0_d l U₀ t₀ ∧ Fn0_d l w s ∧ Rd_entry_d n₀ u₀ t₀ ∧
      N.IsRestrictionOf K (e.map s) x (e.map l) ∧ Rq_candidate_d w P Q T s t₀ := by
  have wN := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  obtain ⟨_,_,l,lw,su,ft,nu,ca⟩ := r
  obtain ⟨l₀,hl,rfl⟩ := (e.full w l).mp lw
  have fX := fn0_function_l (ZF.modelsKP W) fx
  obtain ⟨s,fs,cut,_⟩ := ds_prefix_l K W wN fX (e.mem.mpr hl)
  have finite := (rq_candidate_cut_l W ft (fun _ h => h) ((wN.isOrdinal (ZF.modelsKP W)).mem (e.mem.mpr hl))
    fX.1 fs cut).mp ca
  obtain ⟨l',t₀,_,old,lt,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN
    (e.mem.mpr hl) (fn0_function_l (ZF.modelsKP W) (ft.mono_target_l sub))
  have eq := e.inj lt
  subst l'
  obtain ⟨l',s₀,_,olds,ls,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN (e.mem.mpr hl) fs
  have eq := e.inj ls
  subst l'
  obtain ⟨n₀,u₀,nU,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full nu
  have suc := (image_successor_iff_l (ZF.modelsKP Z) W.1 e.map e.inj e.full).mpr su
  have ft₀ := fn0_of_function_l (ZF.modelsKP Z) old
  exact ⟨t₀,n₀,u₀,l₀,s₀,rfl,rfl,rfl,hl,suc,ft₀,fn0_of_function_l (ZF.modelsKP Z) olds,nU,cut,
    (steel_checked_finite_candidate Z W e.map e.inj e.full hw inh hl ft₀ chart).mpr finite⟩

private theorem copy_quad {D X A δ q : M.Domain} (h : Rd_quad_d D X A δ q) :
    Rd_quad_d (e.map D) (e.map X) (e.map A) (e.map δ) (e.map q) := by
  obtain ⟨p,hp,s,hs,hc⟩ := h
  exact ⟨e.map p,image_kpair_l e.map e.full hp,e.map s,image_kpair_l e.map e.full hs,
    image_kpair_l e.map e.full hc⟩

include Z W in
private theorem pull_rep {U₀ C J U c X A δ q : M.Domain}
    (table : Fn0_d U₀ C J) (uc : Rd_entry_d U c J) (code : Rd_quad_d c X A δ q)
    {g a : N.Domain} (ga : Rq_label_value_d (e.map J) (e.map U) g a) :
    ∃ g₀ a₀, e.map g₀ = g ∧ e.map a₀ = a ∧ Rd_entry_d g₀ a₀ q := by
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have tab := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp table
  have h := (rq_label_value_l W tab ((edge _ _ _).mp uc) (copy_quad e code)).mp ga
  obtain ⟨f,b,fb,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full h
  exact ⟨f,b,rfl,rfl,fb⟩

include Z W in
theorem steel_mixed_rank_representative {w P θ U₀ C J U : M.Domain} {a : N.Domain}
    (chart : Rq_pool_quotients_d Z w P θ U₀ C J) (u : M.mem U U₀)
    (ba : Rq_label_bound_d (e.map J) (e.map U) a) : ∃ g, Rq_label_value_d (e.map J) (e.map U) g a := by
  obtain ⟨c,_,uc⟩ := chart.function.2.1 U u
  obtain ⟨_,X,A,δ,q,_,cd,_,_,quot⟩ := chart.row U c uc
  have fn := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp chart.function
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have en := (edge _ _ _).mp uc
  obtain ⟨d,_,_,h,_,ud,dd,ad⟩ := ba
  have ed := (fn0_function_l (ZF.modelsKP W) fn).1.2 _ _ _ ud en
  subst d
  have hi : N.mem a (e.map δ) := (dd.unique_l (copy_quad e cd)).2.2.1 ▸ ad
  obtain ⟨a₀,h₀,rfl⟩ := (e.full δ a).mp hi
  obtain ⟨f,_,fa⟩ := quot.onto a₀ h₀
  exact ⟨e.map f,(rq_label_value_l W fn en (copy_quad e cd)).mpr ((edge _ _ _).mp fa)⟩

include Z W in
theorem steel_loaded_rep_typed {w P Q T U₀ θ C J : M.Domain} {V idx x t n U i g a : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (r : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t n U i)
    (ga : Rq_label_value_d (e.map J) U g a) : ∃ X, Rq_words_d n (e.map P) X ∧ Fn0_d X (e.map θ) g := by
  obtain ⟨t,n,U,l,s,rfl,rfl,rfl,lw,_,ft,_,nu,_,cand⟩ := steel_loaded_native_prefix Z W e hw inh chart sub fx r
  obtain ⟨_,X,_,_,_,uc,cd,xx,_,quot⟩ := chart.at_l Z (ft.bound_l nu).2 cand nu (fn0_function_l (ZF.modelsKP Z) ft).1.2
  obtain ⟨g,a,rfl,rfl,raw⟩ := pull_rep Z W e chart.function uc cd ga
  have gf := fn0_of_function_l (ZF.modelsKP Z) ((quot.space g).mp (quot.function.input_mem_of_pairMember raw))
  have wN := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have nw := hw.transitive (ZF.modelsKP Z) l lw n (ft.bound_l nu).1
  exact ⟨e.map X,rq_words_image_l Z W e.map e.inj e.full hw wN nw xx,
    (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp gf⟩

include Z W in
/-- For adjacent loaded measures on a finite tower, a true edge gives
an actual member of the copied measure, on every point of which the
selected representatives decrease. The real loading the tower may be new. -/
theorem steel_loaded_rep_drop {w P Q T U₀ θ C J : M.Domain} {V idx x t t' n m U U' i j g g' a b : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (r : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t n U i)
    (r' : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t' m U' j)
    (su : N.SuccessorOf m n) (tt : N.MemberSubset t t')
    (ga : Rq_label_value_d (e.map J) U g a) (gb : Rq_label_value_d (e.map J) U' g' b)
    (step : Rq_label_step_d (e.map θ) (e.map J) U U' a b) :
    ∃ B, N.mem B U' ∧ ∀ v, N.mem v B → Rq_drop_at_d n (e.map P) (e.map θ) g g' v := by
  let k := ZF.modelsKP Z
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) W.1
  obtain ⟨t,n,U,l,s,rfl,rfl,rfl,_,_,ft,_,nu,_,_⟩ := steel_loaded_native_prefix Z W e hw inh chart sub fx r
  obtain ⟨t',m,U',l',s',rfl,rfl,rfl,_,_,ft',_,mv,_,cand⟩ := steel_loaded_native_prefix Z W e hw inh chart sub fx r'
  have oldt := (image_subset_iff_l e.map e.inj e.full).mp tt
  have nu' : Rd_entry_d n U t' := nu.elim fun p hp => ⟨p,hp.1,oldt p hp.2⟩
  have oldsu := (image_successor_iff_l k W.1 e.map e.inj e.full).mpr su
  have nm : M.MemberSubset n m := fun z hz => (oldsu z).mpr (.inl hz)
  obtain ⟨_,X,_,_,_,uc,cd,xx,u,q⟩ := chart.at_l Z (ft'.bound_l nu').2 cand nu' (fn0_function_l k ft').1.2
  obtain ⟨_,Y,_,_,_,vd,dd,yy,v,q'⟩ := chart.at_l Z (ft'.bound_l mv).2 cand mv (fn0_function_l k ft').1.2
  obtain ⟨g,a,rfl,rfl,ga₀⟩ := pull_rep Z W e chart.function uc cd ga
  obtain ⟨g',b,rfl,rfl,gb₀⟩ := pull_rep Z W e chart.function vd dd gb
  have st := (steel_checked_table_step Z W e.map e.inj e.full chart.function uc vd cd dd xx yy nm a b).mpr step
  obtain ⟨B,bu,hB⟩ := (rq_chart_step_l Z cand.2 chart.function uc vd cd dd nu' mv xx yy u.1 v.1 q q' ga₀ gb₀ nm).mp st
  refine ⟨e.map B,e.mem.mpr bu,?_⟩
  intro v hv
  obtain ⟨v,vb,rfl⟩ := (e.full B v).mp hv
  obtain ⟨p,fp,pv,y,hy,z,hz,py,vz,zy⟩ := hB v vb
  exact ⟨e.map p,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp fp,(image_subset_iff_l e.map e.inj e.full).mpr pv,
    e.map y,e.mem.mpr hy,e.map z,e.mem.mpr hz,(edge _ _ _).mp py,(edge _ _ _).mp vz,e.mem.mpr zy⟩

#print axioms steel_loaded_native_prefix
#print axioms steel_mixed_rank_representative
#print axioms steel_loaded_rep_typed
#print axioms steel_loaded_rep_drop
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
