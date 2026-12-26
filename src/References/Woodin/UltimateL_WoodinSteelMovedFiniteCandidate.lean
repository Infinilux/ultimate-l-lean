import UltimateL_WoodinSteelOrdinaryFiniteCandidate
/-! Relative typed finite candidates are absolute across member-full
maps; the full language then moves them along the actual strength
embedding, independent of the outer status of individual measures. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate TypedCandidate / typedCandidate_m (w P Q T s t) in M :=
  ⟪Rq_candidate_d(w,P,Q,T,s,t) ∧
    ∀ n u, rd_entry0_sat_l(n,u,t) → ∀ A ∈ u, ∀ z ∈ A, Fn0_d(n,P,z)⟫

include Z W in
theorem steel_finite_typed_candidate_absolute {w P Q T s t l U₀ : M.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (lw : M.mem l w) (ft : Fn0_d l U₀ t) :
    TypedCandidate (M:=M) w P Q T s t ↔
      TypedCandidate (M:=N) (e.map w) (e.map P) (e.map Q) (e.map T) (e.map s) (e.map t) := by
  let K := ZF.modelsKP Z
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) W.1
  have nw {n u} (nu : Rd_entry_d n u t) := hw.transitive K l lw n (ft.bound_l nu).1
  have sc {n u} (nu : Rd_entry_d n u t) :=
    steel_checked_finite_concentration Z W e.map e.inj e.full (P:=P) (Q:=Q) (T:=T) (s:=s) (t:=t) hw (nw nu)
  constructor
  · rintro ⟨cand,typed⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro n u nu
      obtain ⟨n,u,nu₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e.map e.inj e.full nu
      exact (sc nu₀).mp (cand.1 n u nu₀)
    · intro n m u v nu mv nm
      obtain ⟨n,u,nu₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e.map e.inj e.full nu
      obtain ⟨m,v,mv₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e.map e.inj e.full mv
      have sm := (image_subset_iff_l e.map e.inj e.full).mp nm
      exact (steel_checked_prefix_coherence Z W e.map e.inj e.full (V:=v) hw (nw nu₀) (nw mv₀) sm inh
        (typed n u nu₀)).mp (cand.2 n m u v nu₀ mv₀ sm)
    · intro n u nu A au z za
      obtain ⟨n,u,nu₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e.map e.inj e.full nu
      obtain ⟨A,au₀,rfl⟩ := (e.full u A).mp au
      obtain ⟨z,za₀,rfl⟩ := (e.full A z).mp za
      exact (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp (typed n u nu₀ A au₀ z za₀)
  · rintro ⟨cand,typed⟩
    have typed₀ {n u} (nu : Rd_entry_d n u t) (A) (au : M.mem A u) (z) (za : M.mem z A) :=
      (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mpr
        (typed _ _ ((edge _ _ _).mp nu) _ (e.mem.mpr au) _ (e.mem.mpr za))
    refine ⟨⟨fun n u nu => (sc nu).mpr (cand.1 _ _ ((edge _ _ _).mp nu)),?_⟩,fun _ _ nu => typed₀ nu⟩
    intro n m u v nu mv nm
    exact (steel_checked_prefix_coherence Z W e.map e.inj e.full hw (nw nu) (nw mv) nm inh
      (typed₀ nu)).mpr (cand.2 _ _ _ _ ((edge _ _ _).mp nu) ((edge _ _ _).mp mv)
        ((image_subset_iff_l e.map e.inj e.full).mpr nm))

include Z in
/-- A finite source candidate on the actual κ-cut moves to a candidate
on the actual i(Tκ). This is genuine elementarity through native models,
not an assumption that the rank embedding is member-full. The resulting
rows are exactly pointwise images. -/
theorem steel_window_finite_candidate_image {w δ κ L X R A V Y S B i κ' l s Q Q' T T' t U₀ W₀ : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (lw : M.mem l w) (fs : Fn0_d l w s) (uX : M.mem U₀ X) (ft : Fn0_d l U₀ t)
    (iQ : Rd_entry_d Q Q' i) (iT : Rd_entry_d T T' i)
    (pointwise : ∀ b, M.mem b W₀ ↔ ∃ a, M.mem a U₀ ∧ Rd_entry_d a b i)
    (cand : TypedCandidate (M:=M) w κ Q T s t) :
    ∃ t', Rd_entry_d t t' i ∧ Fn0_d l W₀ t' ∧ TypedCandidate (M:=M) w κ' Q' T' s t' ∧
      ∀ n v, Rd_entry_d n v t' ↔ ∃ u, Rd_entry_d n u t ∧ Rd_entry_d u v i := by
  let tr := v_transitive_l I rank
  let ty := strong.transitive
  let emb := strong.embedding
  let crit := strong.critical
  have wκ := ed_critical_omega_l I Z hw emb tr ty crit
  have iw := crit.fixed w wκ
  have il := crit.fixed l (crit.ordinal.transitive w wκ l lw)
  have is₀ := ed_small_function_fixed_l I Z hw rank lim emb ty crit (crit.ordinal.transitive w wκ l lw) wκ fs
  obtain ⟨c,d,sm,dm,em,src,tgt⟩ := strong.models
  let fn := em.1.1
  obtain ⟨U',_,iU⟩ := fn.2.2 U₀ uX
  obtain ⟨D',bd,lD,uD⟩ := v_joint_bound_l I rank (fn.input_mem_of_pairMember il) uX
  have tx := v_relation_mem_l I rank lim bd (F:=t) (fun p hp => by
    obtain ⟨n,nl,u,uu,pr⟩ := ft.1 p hp; exact ⟨n,lD _ nl,u,uD _ uu,pr⟩)
  obtain ⟨t',_,it⟩ := fn.2.2 t tx
  have moved := (spred_function_l I Z hw emb tr ty il iU it).mp ft
  have rows n v : Rd_entry_d n v t' ↔ ∃ u, Rd_entry_d n u t ∧ Rd_entry_d u v i := by
    have forward {u v} (nu : Rd_entry_d n u t) (uv : Rd_entry_d u v i) : Rd_entry_d n v t' := by
      have nw := (hw.isOrdinal (ZF.modelsKP Z)).transitive l lw n (ft.bound_l nu).1
      exact (spred_entry_l I Z hw emb tr ty (crit.fixed n (crit.ordinal.transitive w wκ n nw)) uv it).mp nu
    refine ⟨fun nv => ?_,fun ⟨_,nu,uv⟩ => forward nu uv⟩
    obtain ⟨u,uu,nu⟩ := ft.2.1 n (moved.bound_l nv).1
    obtain ⟨v',_,uv⟩ := fn.2.2 u (tr U₀ uX u uu)
    exact ⟨u,nu,(fn0_function_l (ZF.modelsKP Z) moved).1.2 n v' v (forward nu uv) nv ▸ uv⟩
  have raw := moved.retarget_l (C:=W₀) (fun n v nv => by
    obtain ⟨u,nu,uv⟩ := (rows n v).mp nv; exact (pointwise v).mpr ⟨u,(ft.bound_l nu).2,uv⟩)
  let nx : Nonempty {v // M.mem v X} := ⟨⟨w,fn.input_mem_of_pairMember iw⟩⟩
  let ny : Nonempty {v // M.mem v Y} := ⟨⟨w,strong.omega_mem⟩⟩
  let C₀ := rt_model_l X nx
  let C₁ := rt_model_l Y ny
  let Z₀ := ZFC.models_zf_l (src.membership_l I Z hw sm nx)
  let Z₁ := ZFC.models_zf_l (tgt.membership_l I Z hw dm ny)
  let incl {D₀ : M.Domain} (ne : Nonempty {v // M.mem v D₀}) (trans : M.TransitiveSet D₀) :
      FullMap (rt_model_l D₀ ne) M :=
    ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y =>
      ⟨fun h => ⟨⟨y,trans a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  let a₀ {p q : M.Domain} (pq : Rd_entry_d p q i) : C₀.Domain := ⟨p,fn.input_mem_of_pairMember pq⟩
  let a₁ {p q : M.Domain} (pq : Rd_entry_d p q i) : C₁.Domain := ⟨q,fn.output_mem_of_pairMember pq⟩
  have candidate₀ : TypedCandidate (M:=C₀) (a₀ iw) (a₀ crit.image) (a₀ iQ) (a₀ iT) (a₀ is₀) (a₀ it) :=
    (steel_finite_typed_candidate_absolute Z₀ Z (incl nx tr) (P:=a₀ crit.image) (rt_omega_l tr nx Z.1 (a₀ iw) hw)
      ⟨a₀ iw,wκ⟩ (l:=a₀ il) lw ((rt_fn_l tr nx Z.1 (a₀ il) (a₀ iU) (a₀ it)).mpr ft)).mpr cand
  let ξ : Env C₀ 6 := ⟨Fin.cases (a₀ iw) (Fin.cases (a₀ crit.image) (Fin.cases (a₀ iQ) (Fin.cases (a₀ iT) (Fin.cases (a₀ is₀) (fun _ => a₀ it))))),fun _ => a₀ iw⟩
  let η : Env C₁ 6 := ⟨Fin.cases (a₁ iw) (Fin.cases (a₁ crit.image) (Fin.cases (a₁ iQ) (Fin.cases (a₁ iT) (Fin.cases (a₁ is₀) (fun _ => a₁ it))))),fun _ => a₁ iw⟩
  let φ : Formula 1 6 := typedCandidate_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have elt := spred_source_l I Z hw emb nx ny φ (typedCandidate_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
    ξ η (Fin.cases iw (Fin.cases crit.image (Fin.cases iQ (Fin.cases iT (Fin.cases is₀ (fun _ => it))))))
  have srcSat := (typedCandidate_sat_l Z₀.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr candidate₀
  have candidate₁ := (typedCandidate_sat_l Z₁.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp (elt.mp srcSat)
  have wk' := (ed_member_l I Z hw emb tr ty iw crit.image).mp wκ
  exact ⟨t',it,raw,(steel_finite_typed_candidate_absolute Z₁ Z (incl ny ty) (P:=a₁ crit.image) (rt_omega_l ty ny Z.1 (a₁ iw) hw)
    ⟨a₁ iw,wk'⟩ (l:=a₁ il) lw ((rt_fn_l ty ny Z.1 (a₁ il) (a₁ iU) (a₁ it)).mpr moved)).mp candidate₁,rows⟩

#print axioms steel_window_finite_candidate_image
#print axioms steel_finite_typed_candidate_absolute
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
