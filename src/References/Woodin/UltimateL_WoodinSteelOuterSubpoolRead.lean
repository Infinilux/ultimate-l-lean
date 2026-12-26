import UltimateL_WoodinSteelRejectedRawCatalog

/-! The native unnumbered table can be carried through a second full
inclusion and thinned to a subpool first chosen in the outer model.
Only finite words are pulled back. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} {O : Structure.{z}}
variable (Z : M.Models ZF) (W : N.Models ZF) (QO : O.Models ZF) (e : FullMap M N) (b : FullMap N O)
local_alias "K" => kp_pair_l (ZF.modelsKP W)
local_alias "I" => kp_pair_l (ZF.modelsKP QO)

include Z W QO in
theorem steel_intermediate_candidate {w P Q T θ U C J : M.Domain} {m t x : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (old : Rq_pool_quotients_d Z w P θ U C J)
    (mw : N.mem m (e.map w)) (ft : Fn0_d m (e.map U) t) (fx : Fn0_d (e.map w) (e.map w) x) :
    Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ↔
      Rq_candidate_d (b.map (e.map w)) (b.map (e.map P)) (b.map (e.map Q)) (b.map (e.map T)) (b.map x) (b.map t) := by
  let kn := ZF.modelsKP W
  let ko := ZF.modelsKP QO
  let c := e.composed b
  have wn := image_omega_kp_l e.map e.inj e.full Z kn hw
  have wo := image_omega_kp_l b.map b.inj b.full W ko wn
  obtain ⟨m₀,t₀,mw₀,ft₀,rfl,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wn mw (fn0_function_l kn ft)
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l K W wn (fn0_function_l kn fx) mw
  obtain ⟨m',s₀,_,_,eq,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wn mw sf
  obtain rfl := e.inj eq
  have sc := (rq_candidate_cut_l W (P:=e.map P) (Q:=e.map Q) (T:=e.map T) ft (fun _ h => h)
    ((wn.isOrdinal kn).mem mw) (fn0_function_l kn fx).1 sf cut)
  have image {i X Y : N.Domain} (fi : N.IsSetFunctionFromTo K i X Y) :=
    image_function_l (hEN:=QO.1) (hPN:=KP.exists_pair ko) b.map b.inj b.full fi
  have ft' := fn0_of_function_l ko (image (fn0_function_l kn ft))
  have cut' := image_restriction_l W QO b.map b.inj b.full (fn0_function_l kn fx).1.1 cut
  have sc' := rq_candidate_cut_l QO (P:=c.map P) (Q:=c.map Q) (T:=c.map T) ft' (fun _ h => h)
    ((wo.isOrdinal ko).mem (b.mem.mpr mw)) (image (fn0_function_l kn fx)).1 (image sf) cut'
  have f₀ := fn0_of_function_l (ZF.modelsKP Z) ft₀
  exact sc.trans ((steel_checked_finite_candidate Z W e.map e.inj e.full hw inh mw₀ f₀ old).symm.trans
    ((steel_checked_finite_candidate Z QO c.map c.inj c.full hw inh mw₀ f₀ old).trans sc'.symm))

private theorem quad_up {c X A δ q : N.Domain} (h : Rd_quad_d c X A δ q) :
    Rd_quad_d (b.map c) (b.map X) (b.map A) (b.map δ) (b.map q) := by
  obtain ⟨p,hp,r,hr,hc⟩ := h
  exact ⟨b.map p,image_kpair_l b.map b.full hp,b.map r,image_kpair_l b.map b.full hr,image_kpair_l b.map b.full hc⟩

include W QO in
private theorem bound_up {J U a : N.Domain} (h : Rq_label_bound_d J U a) :
    Rq_label_bound_d (b.map J) (b.map U) (b.map a) := by
  obtain ⟨c,X,A,δ,q,uc,cc,ad⟩ := h
  exact ⟨b.map c,b.map X,b.map A,b.map δ,b.map q,
    (image_entry_iff_l b.map b.inj b.full (KP.exists_pair (ZF.modelsKP W)) QO.1 _ _ _).mp uc,quad_up b cc,b.mem.mpr ad⟩

include W QO in
private theorem step_up {θ J U V a d : N.Domain} (h : Rq_label_step_d θ J U V a d) :
    Rq_label_step_d (b.map θ) (b.map J) (b.map U) (b.map V) (b.map a) (b.map d) := by
  obtain ⟨c,c',X,Y,A,B,δ,γ,q,r,t,z,uc,vd,cx,dy,ft,law,lift,dz⟩ := h
  have edge := image_entry_iff_l b.map b.inj b.full (KP.exists_pair (ZF.modelsKP W)) QO.1
  exact ⟨b.map c,b.map c',b.map X,b.map Y,b.map A,b.map B,b.map δ,b.map γ,b.map q,b.map r,b.map t,b.map z,
    (edge _ _ _).mp uc,(edge _ _ _).mp vd,quad_up b cx,quad_up b dy,(rq_fn_image_l W QO b.map b.inj b.full _ _ _).mp ft,
    rq_prefix_law_image_l W QO b.map b.inj b.full ft law,(steel_checked_lift_read W QO b.map b.inj b.full _).mpr
      ⟨z,rfl,lift⟩,b.mem.mpr dz⟩

include Z W QO in
/-- Read a native unnumbered atlas using a genuinely outer index and
subpool. The latter objects are not assumed to lift back to either
earlier model. The real may be new over the original chart source. -/
theorem steel_read_outer_subpool {w P Q T θ U C J Λ : M.Domain} {x D H : N.Domain} {V L idx z : O.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (old : Rq_pool_quotients_d Z w P θ U C J)
    (fx : Fn0_d (e.map w) (e.map w) x)
    (dom : ∀ t, N.mem t D ↔ (∃ m, N.mem m (e.map w) ∧ Fn0_d m (e.map U) t) ∧
      Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x t ∧ ∃ p, N.mem p t)
    (labels : Rq_common_labels_d (e.map U) (e.map θ) D (e.map J) (e.map Λ) H)
    (sub : O.MemberSubset V (b.map (e.map U))) (words : Fseq_space_d I (b.map (e.map w)) V L)
    (ix : O.IsSetInjectionFromTo I idx L (b.map (e.map w))) (zΛ : O.mem z (b.map (e.map Λ)))
    (range : ∀ u a, Rq_label_bound_d J u a → M.mem a Λ) :
    ∃ f, Fn0_d (b.map (e.map w)) (b.map (e.map Λ)) f ∧
      Rq_checks_d (b.map (e.map w)) (b.map (e.map P)) (b.map (e.map Q)) (b.map (e.map T))
        V idx (b.map (e.map θ)) (b.map (e.map J)) (b.map (e.map w)) (b.map x) f := by
  let kn := ZF.modelsKP W
  let ko := ZF.modelsKP QO
  let c := e.composed b
  have wn := image_omega_kp_l e.map e.inj e.full Z kn hw
  have wo := image_omega_kp_l b.map b.inj b.full W ko wn
  obtain ⟨A₀,_,nodes,_⟩ := rq_candidates_l QO (P:=c.map P) (Q:=c.map Q) (D:=c.map T) (x:=b.map x) wo words
  obtainₛ D',cut := ⟪t ∈ A₀ | ∃ p, p ∈ t⟫
  have data t : O.mem t D' ↔ (∃ m, O.mem m (c.map w) ∧ Fn0_d m V t) ∧
      Rq_candidate_d (c.map w) (c.map P) (c.map Q) (c.map T) (b.map x) t ∧ ∃ p, O.mem p t := by
    have len : O.mem t L ↔ ∃ m, O.mem m (c.map w) ∧ Fn0_d m V t :=
      (words t).trans (exists_congr fun _ => and_congr_right fun _ => ⟨fn0_of_function_l ko,fn0_function_l ko⟩)
    rw [cut,nodes,len,and_assoc]
    rfl
  have incl : O.MemberSubset D' (b.map D) := by
    intro t ht
    obtain ⟨⟨m,mw,ft⟩,cand,p,pt⟩ := (data t).mp ht
    obtain ⟨m,t,mw₀,ft₀,rfl,rfl⟩ := image_finite_function_pull_l W QO b.map b.inj b.full wn wo mw
      (fn0_function_l ko (ft.mono_target_l sub))
    obtain ⟨p,hp,rfl⟩ := (b.full t p).mp pt
    have f₀ := fn0_of_function_l kn ft₀
    exact b.mem.mpr ((dom t).mpr ⟨⟨m,mw₀,f₀⟩,(steel_intermediate_candidate Z W QO e b hw inh old mw₀ f₀ fx).mpr cand,p,hp⟩)
  obtain ⟨H',res⟩ := ZF.exists_restriction QO I (b.map H) D'
  have fullFn := (rq_fn_image_l W QO b.map b.inj b.full _ _ _).mp labels.function
  have hf := res.isSetFunctionFromTo (fn0_function_l ko fullFn) incl
  have read {t n u l d} (td : Rd_entry_d t d H') (ft : Fn0_d l V t)
      (sc : O.SuccessorOf l n) (nu : Rd_entry_d n u t) :
      ∃ t₀ d₀ l₀ n₀ u₀, b.map t₀ = t ∧ b.map d₀ = d ∧ b.map l₀ = l ∧ b.map n₀ = n ∧ b.map u₀ = u ∧
        Rd_entry_d t₀ d₀ H ∧ Fn0_d l₀ (e.map U) t₀ ∧ N.SuccessorOf l₀ n₀ ∧ Rd_entry_d n₀ u₀ t₀ := by
    obtain ⟨t₀,d₀,td₀,rfl,rfl⟩ := image_entry_pull_l kn QO.1 b.map b.inj b.full ((res.2 t d).mp td).2
    obtain ⟨n₀,u₀,nu₀,rfl,rfl⟩ := image_entry_pull_l kn QO.1 b.map b.inj b.full nu
    obtain ⟨⟨l₀,_,ft₀⟩,_⟩ := (dom t₀).mp (labels.function.bound_l td₀).1
    have cp := (rq_fn_image_l W QO b.map b.inj b.full _ _ _).mp ft₀
    have eq := (fn0_function_l ko cp).2.1.eq QO.1 (fn0_function_l ko ft).2.1
    exact ⟨t₀,d₀,l₀,n₀,u₀,rfl,rfl,eq,rfl,rfl,td₀,ft₀,
      (image_successor_iff_l kn QO.1 b.map b.inj b.full).mpr (eq.symm ▸ sc),nu₀⟩
  have labels' : Rq_common_labels_d V (c.map θ) D' (c.map J) (c.map Λ) H' := by
    refine ⟨fn0_of_function_l ko hf,?_,?_⟩
    · intro t d n l u td ft sc nu
      obtain ⟨t,d,l,n,u,rfl,rfl,rfl,rfl,rfl,td₀,ft₀,sc₀,nu₀⟩ := read td ft sc nu
      exact bound_up W QO b (labels.labels t d n l u td₀ ft₀ sc₀ nu₀)
    · intro t s d a n m l h u v td sa ft fs sc sc' nu mv ts nm
      obtain ⟨t,d,l,n,u,rfl,rfl,rfl,rfl,rfl,td₀,ft₀,sc₀,nu₀⟩ := read td ft sc nu
      obtain ⟨s,a,h,m,v,rfl,rfl,rfl,rfl,rfl,sa₀,fs₀,sc₁,mv₀⟩ := read sa fs sc' mv
      exact step_up W QO b (labels.step t s d a n m l h u v td₀ sa₀ ft₀ fs₀ sc₀ sc₁ nu₀ mv₀
        ((image_subset_iff_l b.map b.inj b.full).mp ts) (b.mem.mp nm))
  exact rq_numbered_labels_l QO wo ix zΛ data labels' (steel_native_label_range_copies Z QO c range)

#print axioms steel_read_outer_subpool
#print axioms steel_intermediate_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
