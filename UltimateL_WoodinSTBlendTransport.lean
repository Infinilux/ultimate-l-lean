import UltimateL_WoodinSTBlendSound
import UltimateL_WoodinGHLarsonSliceWitnesses

/-! A labelled component embeds histories by actual pointwise
composition. Its first strategy is extended (arbitrarily off the
component) to a total strategy on the full ordinal arena. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w X D H σ R A V O S P L B τ E θ f Y t : M.Domain}

set_predicate GhSTImitates / ghSTImitates_m (f V σ t) in M using J :=
  ⟪∀ h ∈ V, ∀ k p q, Fseq_recode_d(f,h,k) →
    rd_entry0_sat_l(h,p,σ) → rd_entry0_sat_l(p,q,f) → rd_entry0_sat_l(k,q,t)⟫

theorem gh_st_extend_strategy (od : M.IsOrdinal D) (nz : ∃ d, M.mem d D)
    (hist : Fseq_space_d J w D H) (localHist : Fseq_space_d J w A V)
    (emb : M.IsSetInjectionFromTo J f A D) (sf : Fn0_d V A σ) :
    ∃ t, Fn0_d H D t ∧ GhSTImitates Z f V σ t := by
  obtain ⟨d,dd⟩ := nz
  obtainₛ U,un := ⟪H ∪ D⟫
  obtainₛ R,_rel,read := ⟪k,q ∈ U | ∃ h ∈ V, ∃ p, Fseq_recode_d(f,h,k) ∧
    rd_entry0_sat_l(h,p,σ) ∧ rd_entry0_sat_l(p,q,f)⟫ using J
  obtain ⟨t,tf,_,get⟩ := gh_larson_totalize_ordinal_response Z (A:=H) (R:=R)
    od (show M.MemberSubset D D from fun _ => id) dd
  refine ⟨t,tf,?_⟩
  intro h hv k p q recode hp pq
  obtain ⟨n,nw,hf⟩ := (localHist h).mp hv
  have kh := (hist k).mpr ⟨n,nw,Fseq_recode_d.function_l J Z emb.1 hf recode⟩
  have qd := emb.1.output_mem_of_pairMember pq
  obtain ⟨r,_,kr⟩ := (fn0_function_l K tf).2.2 k kh
  have kr' := get k r kr ⟨q,qd,(read k q).mpr ⟨(un k).mpr (.inl kh),
    (un q).mpr (.inr qd),h,hv,p,recode,hp,pq⟩⟩
  obtain ⟨_,_,h',hv',p',rec',hp',p'r⟩ := (read k r).mp kr'
  obtain ⟨_,_,hf'⟩ := (localHist h').mp hv'
  have eq := Z.1.eq_of_same_members h h' (fun u =>
    ⟨(Fseq_recode_d.subset_l J emb hf recode rec').mpr (fun _ => id) u,
     (Fseq_recode_d.subset_l J emb hf' rec' recode).mpr (fun _ => id) u⟩)
  subst h'
  obtain rfl := (fn0_function_l K sf).1.2 h p p' hp hp'
  exact emb.1.1.2 p r q p'r pq ▸ kr

set_predicate GhSTSlice / ghSTSlice_m (A f X Y) in M :=
  ⟪∀ a, a ∈ Y ↔ a ∈ A ∧ ∃ d ∈ X, rd_entry0_sat_l(a,d,f)⟫

theorem gh_st_slice_closed (localHist : Fseq_space_d J w A V)
    (emb : M.IsSetInjectionFromTo J f A D) (sf : Fn0_d V A σ)
    (copy : GhSTImitates Z f V σ t) (slice : GhSTSlice (M:=M) A f X Y)
    (closed : GhSTStrategyClosed (M:=M) w X t) :
    GhSTStrategyClosed (M:=M) w Y σ := by
  intro n nw h hf p hp
  have sub : M.MemberSubset Y A := fun a ay => ((slice a).mp ay).1
  have hf' := fn0_function_l K (gh_st_word_mono Z sub hf)
  obtain ⟨k,kf,recoded⟩ := ZF.fseq_compose_l J Z emb.1 hf'
  have kx : M.IsSetFunctionFromTo J k n X := by
    refine ⟨kf.1,kf.2.1,?_⟩
    intro i inn
    obtain ⟨a,ay,ia⟩ := hf.2.1 i inn
    obtain ⟨_,d,dx,ad⟩ := (slice a).mp ay
    exact ⟨d,dx,(recoded.2 i d).mpr ⟨a,ia,ad⟩⟩
  have pa := (sf.bound_l hp).2
  obtain ⟨q,_,pq⟩ := emb.1.2.2 p pa
  have kq := copy h ((localHist h).mpr ⟨n,nw,hf'⟩) k p q recoded hp pq
  exact (slice p).mpr ⟨pa,q,closed n nw k (fn0_of_function_l K kx) q kq,pq⟩

theorem gh_st_slice_count (hw : M.IsOmega w)
    (emb : M.IsSetInjectionFromTo J f A D) (slice : GhSTSlice (M:=M) A f X Y)
    (small : M.CardinalLessOrEqual J X w) :
    M.CardinalLessOrEqual J Y w := by
  obtain ⟨g,gf,gi⟩ := small
  obtainₛ U,un := ⟪Y ∪ w⟫
  obtainₛ F,_rel,read := ⟪a,i ∈ U | ∃ d ∈ X, rd_entry0_sat_l(a,d,f) ∧
    rd_entry0_sat_l(d,i,g)⟫ using J
  refine gh_hull_number Z hw (F:=F) ?_ ?_
  · intro a ay
    obtain ⟨_,d,dx,ad⟩ := (slice a).mp ay
    obtain ⟨i,iw,di⟩ := gf.2.2 d dx
    exact ⟨i,iw,(read a i).mpr ⟨(un a).mpr (.inl ay),(un i).mpr (.inr iw),d,dx,ad,di⟩⟩
  intro a b i ai bi
  obtain ⟨_,_,d,_,ad,di⟩ := (read a i).mp ai
  obtain ⟨_,_,e,_,be,ei⟩ := (read b i).mp bi
  obtain rfl := gi d e i di ei
  exact emb.2 a b d ad be

#print axioms gh_st_extend_strategy
#print axioms gh_st_slice_closed
#print axioms gh_st_slice_count
end UltimateL.Intro.RankMarker
