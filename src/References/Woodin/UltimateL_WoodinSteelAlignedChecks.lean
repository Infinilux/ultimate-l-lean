import UltimateL_WoodinSteelAlignedProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingNodes

/-! The raw label order versus the genuine lifted order on a selected
ambient family. Only a finite loaded prefix is pulled into the native
model; neither an infinite real nor its numbering is pulled back. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private theorem bound_of_quad {D C J U c X A δ q a : N.Domain} (table : Fn0_d D C J)
    (uc : Rd_entry_d U c J) (code : Rd_quad_d c X A δ q) : Rq_label_bound_d J U a ↔ N.mem a δ := by
  refine ⟨?_,fun h => ⟨c,X,A,δ,q,uc,code,h⟩⟩
  rintro ⟨d,_,_,_,_,ud,dc,ha⟩
  have eq := table.2.2 U (table.bound_l ud).1 d (table.bound_l ud).2 c (table.bound_l uc).2 ud uc
  subst d
  exact (dc.unique_l code).2.2.1 ▸ ha

include Z W in
theorem steel_aligned_label_bound {w P θ κ U₀ C J : M.Domain} {U' C' J' π u v a : N.Domain}
    (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (new : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) U' C' J')
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (hu : N.mem u (e.map U₀)) (uv : Rd_entry_d u v π) :
    Rq_label_bound_d (e.map J) u a ↔ Rq_label_bound_d J' v a := by
  obtain ⟨U,uU,rfl⟩ := (e.full U₀ u).mp hu
  obtain ⟨c,_,uc⟩ := old.function.2.1 U uU
  obtain ⟨_,X,A,δ,q,_,cc,_,_,_⟩ := old.row U c uc
  obtain ⟨d,A',r,vd,dc,_⟩ := lifted.read U c X A δ q v uc cc uv
  have code : Rd_quad_d (e.map c) (e.map X) (e.map A) (e.map δ) (e.map q) := by
    obtain ⟨i,hi,j,hj,h⟩ := cc
    exact ⟨e.map i,image_kpair_l e.map e.full hi,e.map j,image_kpair_l e.map e.full hj,image_kpair_l e.map e.full h⟩
  have jf := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp old.function
  have ent := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 _ _ _).mp uc
  exact (bound_of_quad jf ent code).trans (bound_of_quad new.function vd dc).symm

include Z W in
theorem steel_aligned_loaded_step {w P Q T θ κ U₀ C J Λ : M.Domain} {V U' C' J' π idx x t n m u v u' v' i a b : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P)
    (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (new : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) U' C' J')
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (r : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t m v i)
    (nu : Rd_entry_d n u t) (nm : N.MemberSubset n m)
    (uu : Rd_entry_d u u' π) (vv : Rd_entry_d v v' π)
    (ha : N.mem a (e.map Λ)) (hb : N.mem b (e.map Λ)) :
    Rq_label_step_d (e.map θ) (e.map J) u v a b ↔ Rq_label_step_d (e.map θ) J' u' v' a b := by
  obtain ⟨t,m,v,l,s,rfl,rfl,rfl,_,_,ft,_,mv,_,ca⟩ := steel_loaded_native_prefix Z W e hw inh old sub fx r
  obtain ⟨n,u,nu₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full nu
  obtain ⟨a,_,rfl⟩ := (e.full Λ a).mp ha
  obtain ⟨b,_,rfl⟩ := (e.full Λ b).mp hb
  have inc := (image_subset_iff_l e.map e.inj e.full).mp nm
  have det := (fn0_function_l (ZF.modelsKP Z) ft).1.2
  obtain ⟨c,X,A,δ,q,uc,cc,xx,_,_⟩ := old.at_l Z (ft.bound_l nu₀).2 ca nu₀ det
  obtain ⟨d,Y,B,γ,p,vd,dc,yy,_,_⟩ := old.at_l Z (ft.bound_l mv).2 ca mv det
  exact (steel_checked_table_step Z W e.map e.inj e.full old.function uc vd cc dc xx yy inc a b).symm.trans
    (rq_label_step_image_l Z W e.map e.inj e.full old new lifted ca ft nu₀ mv inc uu vv)

include Z W in
/-- Equality of the full rank checks, including a new real and a new
infinite label assignment. The source word numbering is arbitrary in the
ambient model and the target numbering is its transport along the actual
restricted alphabet bijection. -/
theorem steel_aligned_checks {w P Q T κ θ U₀ C J Λ : M.Domain}
    {V U' C' J' π V' r L idx idx' x f : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P)
    (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (new : Rq_pool_quotients_d W (e.map w) (e.map P) (e.map θ) U' C' J')
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) (rb : N.IsSetBijectionFromTo K r V V')
    (edges : ∀ u v, Rd_entry_d u v r ↔ N.mem u V ∧ Rd_entry_d u v π)
    (words : Fseq_space_d K (e.map w) V L) (ix : N.IsSetFunctionFromTo K idx L (e.map w))
    (nums : ∀ y j, Rd_entry_d y j idx' ↔ ∃ t, Rd_entry_d t j idx ∧ Fseq_recode_d K r t y)
    (fx : Fn0_d (e.map w) (e.map w) x) (ff : Fn0_d (e.map w) (e.map Λ) f) :
    Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map θ) (e.map J) (e.map w) x f ↔
      Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T) V' idx' (e.map θ) J' (e.map w) x f := by
  let k := ZF.modelsKP W
  let Ready v j t n u i := Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) v j (e.map w) x t n u i
  have global {m t t'} (ft : Fn0_d m V t) (rec : Fseq_recode_d K r t t') : Fseq_recode_d K π t t' := by
    refine ⟨rec.1,fun n v => (rec.2 n v).trans ?_⟩
    exact exists_congr fun u => and_congr_right fun nu => (edges u v).trans
      ⟨And.right,fun uv => ⟨(ft.bound_l nu).2,uv⟩⟩
  have up {t n u i} (rr : Ready V idx t n u i) :
      ∃ y v, Fseq_recode_d K r t y ∧ Rd_entry_d u v r ∧ Ready V' idx' y n v i := by
    obtain ⟨iw,ti,m,mw,sc,ft,nu,ca⟩ := rr
    obtain ⟨y,fy,rec⟩ := ZF.fseq_compose_l K W rb.1.1 (fn0_function_l k ft)
    obtain ⟨v,_,uv⟩ := rb.1.1.2.2 u (ft.bound_l nu).2
    exact ⟨y,v,rec,uv,iw,(nums y i).mpr ⟨t,ti,rec⟩,m,mw,sc,fn0_of_function_l k fy,
      (rec.2 n v).mpr ⟨u,nu,uv⟩,(steel_aligned_finite_candidate Z W e hw inh old lifted sub fx mw ft (global ft rec)).mp ca⟩
  have down {y n v i} (rr : Ready V' idx' y n v i) :
      ∃ t u, Fseq_recode_d K r t y ∧ Rd_entry_d u v r ∧ Ready V idx t n u i := by
    obtain ⟨iw,yi,m,mw,sc,fy,nv,ca⟩ := rr
    obtain ⟨t,ti,rec⟩ := (nums y i).mp yi
    obtain ⟨l,_,tf⟩ := (words t).mp (ix.input_mem_of_pairMember ti)
    have eq := (rec.function_l K W rb.1.1 tf).2.1.eq W.1 (fn0_function_l k fy).2.1
    subst l
    have ft := fn0_of_function_l k tf
    obtain ⟨u,nu,uv⟩ := (rec.2 n v).mp nv
    exact ⟨t,u,rec,uv,iw,ti,m,mw,sc,ft,nu,
      (steel_aligned_finite_candidate Z W e hw inh old lifted sub fx mw ft (global ft rec)).mpr ca⟩
  have step {t y t₁ y₁ n m u v u' v' i j a b}
      (rt : Ready V idx t n u i) (rt₁ : Ready V idx t₁ m v j) (uu : Rd_entry_d u u' r) (vv : Rd_entry_d v v' r)
      (tr : Fseq_recode_d K r t y) (tr₁ : Fseq_recode_d K r t₁ y₁)
      (su : N.SuccessorOf m n) (ia : Rd_entry_d i a f) (jb : Rd_entry_d j b f) :
      (N.MemberSubset t t₁ ↔ N.MemberSubset y y₁) ∧
      (N.MemberSubset t t₁ → (Rq_label_step_d (e.map θ) (e.map J) u v a b ↔ Rq_label_step_d (e.map θ) J' u' v' a b)) := by
    obtain ⟨_,_,_,_,_,ft,nu,_⟩ := rt
    refine ⟨tr.subset_l K rb.1 (fn0_function_l k ft) tr₁,fun tt => ?_⟩
    have nu₁ : Rd_entry_d n u t₁ := nu.elim fun p h => ⟨p,h.1,tt p h.2⟩
    exact steel_aligned_loaded_step Z W e hw inh old new lifted sub fx rt₁ nu₁
      (fun a am => (su a).mpr (.inl am)) ((edges u u').mp uu).2 ((edges v v').mp vv).2 (ff.bound_l ia).2 (ff.bound_l jb).2
  have bound {u v a} (uv : Rd_entry_d u v r) :=
    steel_aligned_label_bound Z W e (a:=a) old new lifted (sub _ ((edges u v).mp uv).1) ((edges u v).mp uv).2
  constructor
  · intro h
    refine ⟨fun y n v i ry a ia => ?_,fun y y₁ n m u' v' i j ry ry₁ su yy a b ia jb => ?_⟩
    · obtain ⟨t,u,_,uv,rt⟩ := down ry
      exact (bound uv).mp (h.1 t n u i rt a ia)
    · obtain ⟨t,u,tr,uu,rt⟩ := down ry
      obtain ⟨t₁,v,tr₁,vv,rt₁⟩ := down ry₁
      have both := step rt rt₁ uu vv tr tr₁ su ia jb
      have tt := both.1.mpr yy
      exact (both.2 tt).mp (h.2 t t₁ n m u v i j rt rt₁ su tt a b ia jb)
  · intro h
    refine ⟨fun t n u i rt a ia => ?_,fun t t₁ n m u v i j rt rt₁ su tt a b ia jb => ?_⟩
    · obtain ⟨y,v,_,uv,ry⟩ := up rt
      exact (bound uv).mpr (h.1 y n v i ry a ia)
    · obtain ⟨y,u',tr,uu,ry⟩ := up rt
      obtain ⟨y₁,v',tr₁,vv,ry₁⟩ := up rt₁
      have both := step rt rt₁ uu vv tr tr₁ su ia jb
      exact (both.2 tt).mpr (h.2 y y₁ n m u' v' i j ry ry₁ su (both.1.mp tt) a b ia jb)

#print axioms steel_aligned_checks
#print axioms steel_aligned_loaded_step
#print axioms steel_aligned_label_bound
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
