import UltimateL_WoodinSteelSeedAttemptRank
import UltimateL_WoodinSteelPositiveSeedRows
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! The fixed rank of the ground seed attempt forbids even new branches
and new sequences of old representatives simultaneously. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
private theorem copied_seed_pull {H F i a n : M.Domain} {v : N.Domain}
    (hit : SeedAt (M:=N) (e.map H) (e.map F) (e.map i) (e.map a) (e.map n) v) :
    ∃ v₀, e.map v₀ = v ∧ SeedAt (M:=M) H F i a n v₀ := by
  obtain ⟨s,u,fs,sa,su,uv⟩ := hit
  obtain ⟨s,u,su₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full su
  obtain ⟨t,v,tv,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full uv
  have same := e.inj eq
  subst t
  exact ⟨v,rfl,s,u,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mpr fs,
    (image_subset_iff_l e.map e.inj e.full).mp sa,su₀,tv⟩

include Z W in
private theorem copied_drop_pull {n P θ f g v : M.Domain}
    (h : Rq_drop_at_d (e.map n) (e.map P) (e.map θ) (e.map f) (e.map g) (e.map v)) :
    Rq_drop_at_d n P θ f g v := by
  obtain ⟨s,fs,sv,a,aθ,b,bθ,sa,vb,ba⟩ := h
  obtain ⟨s,a,sa₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full sa
  obtain ⟨u,b,ub,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full vb
  have same := e.inj eq
  subst u
  exact ⟨s,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mpr fs,
    (image_subset_iff_l e.map e.inj e.full).mp sv,a,e.mem.mp aθ,b,e.mem.mp bθ,sa₀,ub,e.mem.mp ba⟩

include Z W in
private theorem copied_attempt_pull {w H P F i θ R a q l : M.Domain}
    (hw : M.IsOmega w) (lw : M.mem l w) (fq : Fn0_d l R q)
    (h : AttemptCell (M:=N) (e.map H) (e.map P) (e.map F) (e.map i) (e.map θ) (e.map a) (e.map q)) :
    AttemptCell (M:=M) H P F i θ a q := by
  let K := ZF.modelsKP Z
  have wn := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) W.1
  constructor
  · intro n g ng
    obtain ⟨⟨X',ws,fg⟩,v,A,hit,av⟩ := h.1 (e.map n) (e.map g) ((edge _ _ _).mp ng)
    obtain ⟨v,rfl,hit₀⟩ := copied_seed_pull Z W e hit
    obtain ⟨A,aV,rfl⟩ := (e.full _ _).mp av
    obtain ⟨X,sx⟩ := ZF.exists_functionSpace Z I n P
    have ws₀ := (rq_words_l Z).mpr sx
    have ws' := rq_words_image_l Z W e.map e.inj e.full hw wn (hw.transitive K l lw n (fq.bound_l ng).1) ws₀
    obtain rfl := W.1.eq_of_same_members X' (e.map X) (fun t => (ws t).trans (ws' t).symm)
    exact ⟨⟨X,ws₀,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mpr fg⟩,v,A,hit₀,aV⟩
  · intro n m f g sm nf mg
    obtain ⟨v,A,hit,av,drop⟩ := h.2 (e.map n) (e.map m) (e.map f) (e.map g)
      ((image_successor_iff_l K W.1 e.map e.inj e.full).mp sm) ((edge _ _ _).mp nf) ((edge _ _ _).mp mg)
    obtain ⟨v,rfl,hit₀⟩ := copied_seed_pull Z W e hit
    obtain ⟨A,aV,rfl⟩ := (e.full _ _).mp av
    exact ⟨v,A,hit₀,aV,fun t ht => copied_drop_pull Z W e (drop _ (e.mem.mpr ht))⟩

include W in
private theorem restrict_attempt {w H P F i θ R y q s h l : N.Domain}
    (hw : N.IsOmega w) (lw : N.mem l w) (ff : Fn0_d w H y) (eqf : N.IsRestrictionOf J s y l)
    (_fq : Fn0_d w R q) (eqh : N.IsRestrictionOf J h q l)
    (cell : AttemptCell (M:=N) H P F i θ y q) : AttemptCell (M:=N) H P F i θ s h := by
  let K := ZF.modelsKP W
  let fy := fn0_function_l K ff
  let sf := eqf.isSetFunctionFromTo fy ((hw.isOrdinal K).transitive.memberSubset lw)
  have smaller {n v} (nl : N.mem n l) (hit : SeedAt (M:=N) H F i y n v) : SeedAt (M:=N) H F i s n v := by
    obtain ⟨r,u,fr,ry,ru,uv⟩ := hit
    let rf := fn0_function_l K fr
    exact ⟨r,u,fr,ds_prefix_mono_l J rf sf.1 ((ds_restrict_iff_l J rf fy.1).mpr ry) eqf
      (((hw.isOrdinal K).mem lw).transitive.memberSubset nl),ru,uv⟩
  constructor
  · intro n g ng
    obtain ⟨nl,ng⟩ := (eqh.2 n g).mp ng
    obtain ⟨typed,v,A,hit,av⟩ := cell.1 n g ng
    exact ⟨typed,v,A,smaller nl hit,av⟩
  · intro n m g g' suc ng mg
    obtain ⟨_,ng⟩ := (eqh.2 n g).mp ng
    obtain ⟨ml,mg⟩ := (eqh.2 m g').mp mg
    obtain ⟨v,A,hit,av,drop⟩ := cell.2 n m g g' suc ng mg
    exact ⟨v,A,smaller ml hit,av,drop⟩

include Z W in
/-- A new bounded seed branch and a new sequence of ground representatives
cannot together descend through its copied rows. The individual functions
are old; neither sequence needs to come from the ground. -/
theorem steel_no_new_seed_descent (C : M.Models ZFC) {w H P F i θ R : M.Domain}
    (hw : M.IsOmega w)
    (positive : ∀ f, Fn0_d w H f → ∃ T, Rq_thread_complete_d w P T ∧
      ∀ n v, M.mem n w → SeedAt (M:=M) H F i f n v → Rd_entry_d n v T)
    {f q : N.Domain} (ff : Fn0_d (e.map w) (e.map H) f) (fq : Fn0_d (e.map w) (e.map R) q) :
    ¬ AttemptCell (M:=N) (e.map H) (e.map P) (e.map F) (e.map i) (e.map θ) f q := by
  intro cell
  let hZF := Z
  let K := ZF.modelsKP Z
  let K' := ZF.modelsKP W
  obtainₛ Y,pair := ⟪H × R⟫ using I
  obtain ⟨D,words⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨S,β,r,tree,rank,cut⟩ := steel_seed_attempt_rank C hw pair words positive
  have wn := image_omega_kp_l e.map e.inj e.full Z K' hw
  have pair' := image_product_l (hEM:=Z.1) (hEN:=W.1) (hPM:=KP.exists_pair K)
    (hPN:=KP.exists_pair K') e.map e.inj e.full pair
  obtain ⟨b,fb,zip⟩ := td_zip_exists_l W pair' ff fq
  have words' := image_fseq_l Z W e.map e.inj e.full hw wn words
  have never := (image_tree_rank_l Z W e.map e.inj e.full rank).no_branch_l W wn words'
    (image_tree_l e.map e.inj e.full tree) (fn0_function_l K' fb)
  apply never
  intro t td tb
  obtain ⟨t,td₀,rfl⟩ := (e.full D t).mp td
  apply e.mem.mpr
  apply (cut t).mpr
  refine ⟨td₀,fun p pd pt => ?_⟩
  obtain ⟨l,lw,pf⟩ := (words p).mp pd
  obtain ⟨j,k,fj,fk,read⟩ := cl_pair_maps_l Z pair
  obtain ⟨a,fa,la⟩ := ZF.fseq_compose_l I Z fj pf
  obtain ⟨h,fh,lh⟩ := ZF.fseq_compose_l I Z fk pf
  have z := td_zip_of_recode_l Z pair fj fk read pf la lh
  have z' := (rq_zip_image_l Z W e.map e.inj e.full fa.1.1 fh.1.1 pf.1.1).mp z
  have fa' := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp (fn0_of_function_l K fa)
  have fh' := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp (fn0_of_function_l K fh)
  have pf' := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp (fn0_of_function_l K pf)
  have below : N.MemberSubset (e.map p) b := fun s hs => tb s
    (((image_subset_iff_l e.map e.inj e.full).mpr pt) s hs)
  obtain ⟨af,hq⟩ := (z'.subset_l W fa' fh' pf' zip).mp below
  have aCut := (ds_restrict_iff_l J (fn0_function_l K' fa') (fn0_function_l K' ff).1).mpr af
  have hCut := (ds_restrict_iff_l J (fn0_function_l K' fh') (fn0_function_l K' fq).1).mpr hq
  exact ⟨l,lw,a,h,fn0_of_function_l K fa,fn0_of_function_l K fh,z,
    copied_attempt_pull Z W e hw lw (fn0_of_function_l K fh)
      (restrict_attempt W wn (e.mem.mpr lw) ff aCut fq hCut cell)⟩

include Z in
/-- The ordinary positive forcing obstruction for the actual Woodin
strength window: one ground seed family serves *all* outer models and all
bounded old representative alphabets, even if both infinite sequences are
new. This is a no-descent result, not joint completeness in the extension. -/
theorem steel_window_universal_seed_obstruction (C : M.Models ZFC)
    {w δ κ L X R₀ A V Y S B i κ' H pool : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (rL : V_d I L V) (limL : M.IsLimitOrdinal L)
    (strong : Wd_closed_strength_d Z w κ L X R₀ A V Y S B i κ')
    (wH : M.mem w H) (HL : M.mem H L) (wδ : M.mem w δ) (κδ : M.mem κ δ)
    (good : CompletePool (M:=M) w κ pool) :
    ∃ F, (∀ a u, Rd_entry_d a u F → M.mem u pool) ∧
      (∀ a u v, Rd_entry_d a u F → Rd_entry_d a v F → u = v) ∧
      ∀ {D : Structure.{v}} (_ZD : D.Models ZF) (d : FullMap M D) (θ R : M.Domain) (f q : D.Domain),
        Fn0_d (d.map w) (d.map H) f → Fn0_d (d.map w) (d.map R) q →
        ¬ AttemptCell (M:=D) (d.map H) (d.map κ') (d.map F) (d.map i) (d.map θ) f q := by
  obtain ⟨_,_,_,_,em,_,_⟩ := strong.models
  have pX := complete_pool_rank Z hw wδ lim rank κδ good
  obtain ⟨P,_,_,_,pointwise⟩ := pointwise_range_of_graph C em.1 ((v_transitive_l I rank).memberSubset pX)
  obtain ⟨F,inside,unique,all⟩ := steel_window_positive_branches Z hw rank lim rL limL strong
    wH HL wδ κδ good (W:=P) pointwise
  refine ⟨F,inside,unique,fun ZD d θ R f q ff fq => steel_no_new_seed_descent Z ZD d C hw ?_ ff fq⟩
  intro f ff
  obtain ⟨_,t,_,_,cc,rows⟩ := all f ff
  exact ⟨t,cc,fun n v nw hit => (rows n v).mpr ⟨nw,by obtain ⟨a,u,fa,af,au,uv⟩ := hit; exact ⟨a,u,fa,af,au,uv⟩⟩⟩

#print axioms steel_window_universal_seed_obstruction
#print axioms steel_no_new_seed_descent
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
