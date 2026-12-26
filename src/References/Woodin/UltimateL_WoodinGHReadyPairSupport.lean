import UltimateL_WoodinGHReadyLocalTruth

/-! Fixed ordinal pair computations have finite support. We retain
the original order, predecessor domain and collapse, not just the answer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate GhPairLess / ghPairLess_m (p q) in M using I :=
  ⟪∃ x y u v m n, OrderedPairConvention.Interpretation.satisfies_code_iff(p, x, y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, u, v) ∧
    Formula.satisfies_isOrdinalMaximum_iff(x, y, m) ∧
    Formula.satisfies_isOrdinalMaximum_iff(u, v, n) ∧
    (m ∈ n ∨ (Formula.satisfies_extensionalEq_iff_eq(m, n) ∧
      (x ∈ u ∨ (Formula.satisfies_extensionalEq_iff_eq(x, u) ∧ y ∈ v))))⟫

private set_predicate GhPairOrder / ghPairOrder_m (a X R) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(X, a, a) ∧
    (Formula.satisfies_isRelation_iff(R) ∧
      ∀ p q, Formula.satisfies_orderedPairMem_iff(p, q, R) → p ∈ X ∧ q ∈ X) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p, q, R) ↔ p ∈ X ∧ q ∈ X ∧ GhPairLess(p, q))⟫

set_predicate GhPairCert / ghPairCert_m (T a b c) in M using I :=
  ⟪a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ ∃ t ∈ T, ∃ p ∈ T, ∃ X ∈ T, ∃ R ∈ T, ∃ D ∈ T, ∃ F ∈ T,
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,b) ∧
    Formula.satisfies_isOrdinal_iff(t) ∧ GhPairOrder(t,X,R) ∧ p ∈ X ∧
    Formula.satisfies_isPredecessorSet_iff(D,R,X,p) ∧
    Formula.satisfies_isWellOrderCollapseFunction_iff(F,R,X,D) ∧ Formula.satisfies_isRange_iff(c,F)⟫

set_predicate GhPairBelow / ghPairBelow_m (U T c) in M using I :=
  ⟪∀ a b, GhPairCert(U,a,b,c) → GhPairCert(T,a,b,c) ∧
    ∀ d e, GhPairCert(U,d,e,b) → GhPairCert(T,d,e,b)⟫
end

theorem gh_pair_cert_up {T U a b c : M.Domain} (tu : M.MemberSubset T U)
    (h : GhPairCert J T a b c) : GhPairCert J U a b c := by
  obtain ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,m⟩ := h
  exact ⟨tu a at',tu b bt,tu c ct,t,tu t tt,p,tu p pt,X,tu X xt,R,tu R rt,D,tu D dt,F,tu F ft,m⟩

theorem gh_pair_below_up {U T V c : M.Domain} (tv : M.MemberSubset T V)
    (h : GhPairBelow J U T c) : GhPairBelow J U V c :=
  fun a b ab => ⟨gh_pair_cert_up Z tv (h a b ab).1,
    fun d e de => gh_pair_cert_up Z tv ((h a b ab).2 d e de)⟩

theorem gh_pair_cert_ambient {T a b c : M.Domain} (h : GhPairCert J T a b c) :
    Oc_pair_d J a b c := by
  obtain ⟨_,_,_,t,_,p,_,X,_,R,_,D,_,F,_,pair,ord,order,px,pr,cf,ran⟩ := h
  exact ⟨t,p,pair,ord,X,R,order,px,D,F,pr,cf,ran⟩

section
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_pair_cert_read (a b c : (N).Domain) :
    Oc_pair_d I a b c ↔ GhPairCert J T a.val b.val c.val := by
  have cp := rt_kpair_l Z.1 (KP.exists_pair K) tr nt P
  have ord := rt_ordinal_iff_l tr nt K
  have order := rt_oc_order_l Z.1 (KP.exists_pair K) tr nt P
  have pred := rt_predecessor_l Z.1 (KP.exists_pair K) tr nt P
  have collapse := rt_order_collapse_l Z.1 (KP.exists_pair K) tr nt P
  have range := rt_range_l tr nt Z.1 (KP.exists_pair K) P
  constructor
  · rintro ⟨t,p,pair,ot,X,R,o,px,D,F,pr,cf,ran⟩
    exact ⟨a.property,b.property,c.property,t.val,t.property,p.val,p.property,X.val,X.property,
      R.val,R.property,D.val,D.property,F.val,F.property,(cp p a b).mp pair,(ord t).mp ot,
      (order R X t).mp o,px,(pred D R X p).mp pr,(collapse F R X D).mp cf,(range c F).mp ran⟩
  rintro ⟨_,_,_,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ot,o,px,pr,cf,ran⟩
  let t' : (N).Domain := ⟨t,tt⟩
  let p' : (N).Domain := ⟨p,pt⟩
  let X' : (N).Domain := ⟨X,xt⟩
  let R' : (N).Domain := ⟨R,rt⟩
  let D' : (N).Domain := ⟨D,dt⟩
  let F' : (N).Domain := ⟨F,ft⟩
  exact ⟨t',p',(cp p' a b).mpr pair,(ord t').mpr ot,X',R',(order R' X' t').mpr o,px,D',F',
    (pred D' R' X' p').mpr pr,(collapse F' R' X' D').mpr cf,(range c F').mpr ran⟩
end

def GhSupportAt (S κ : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ b, M.mem b κ ∧ ∃ L, Ja_d (M := M) S b L ∧ P L

include Z in
theorem gh_support_finite {S κ U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M := M) S κ U) (L : List M.Domain) (all : ∀ x ∈ L, M.mem x U) :
    GhSupportAt (M := M) S κ (fun T => ∀ x ∈ L, M.mem x T) := by
  have stages : ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → ∀ x ∈ L, M.mem x T := by
    induction L with
    | nil =>
      obtain ⟨b,bk⟩ := lim.2.1
      exact ⟨b,bk,fun _ _ _ _ _ x hx => (List.not_mem_nil hx).elim⟩
    | cons a l ih =>
      obtain ⟨b,bk,persist⟩ := gh_limit_early_support_two Z lim ju
        (P := fun T => M.mem a T) (Q := fun T => ∀ x ∈ l, M.mem x T)
        (gh_limit_early_support Z lim ju a (all a (by simp)))
        (ih (fun x h => all x (List.mem_cons_of_mem _ h)))
      refine ⟨b,bk,fun c T ck inc j x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|xl
      · exact (persist c T ck inc j).1
      exact (persist c T ck inc j).2 x xl
  obtain ⟨b,bk,h⟩ := stages
  obtain ⟨T,t⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) b
  have j : Ja_d (M := M) S b T := ⟨lim.1.mem bk,t⟩
  exact ⟨b,bk,T,j,h b T bk (fun _ h => h) j⟩

include Z in
theorem gh_support_merge {S κ : M.Domain} (ok : M.IsOrdinal κ) {P Q : M.Domain → Prop}
    (p : GhSupportAt (M := M) S κ P) (q : GhSupportAt (M := M) S κ Q) :
    GhSupportAt (M := M) S κ (fun T =>
      (∃ A, M.MemberSubset A T ∧ P A) ∧ (∃ B, M.MemberSubset B T ∧ Q B)) := by
  obtain ⟨a,ak,A,ja,pa⟩ := p
  obtain ⟨b,bk,B,jb,qb⟩ := q
  rcases ok.compare_eq_l Z.1 ak bk with e|ab|ba
  · subst b
    have eq := ja_value_unique_l S (ZF.models_kpi_l Z) ja.2 jb.2
    subst B
    exact ⟨a,ak,A,ja,⟨A,fun _ h => h,pa⟩,A,fun _ h => h,qb⟩
  · exact ⟨b,bk,B,jb,⟨A,ja_mono_l S (ZF.models_kpi_l Z) (jb.1.transitive a ab) ja.2 jb.2,pa⟩,B,fun _ h => h,qb⟩
  exact ⟨a,ak,A,ja,⟨A,fun _ h => h,pa⟩,B,ja_mono_l S (ZF.models_kpi_l Z) (ja.1.transitive b ba) jb.2 ja.2,qb⟩

theorem gh_pair_capture {S κ U a b c : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M := M) S κ U) (h : GhPairCert J U a b c) :
    GhSupportAt (M := M) S κ (fun T => GhPairCert J T a b c) := by
  obtain ⟨au,bu,cu,t,tu,p,pu,X,xu,R,ru,D,du,F,fu,m⟩ := h
  obtain ⟨i,ik,T,j,sub⟩ := gh_support_finite Z lim ju [a,b,c,t,p,X,R,D,F] (by
    simp only [List.forall_mem_cons]
    exact ⟨au,bu,cu,tu,pu,xu,ru,du,fu,by simp⟩)
  simp only [List.forall_mem_cons] at sub
  obtain ⟨a',b',c',t',p',x',r',d',f',_⟩ := sub
  exact ⟨i,ik,T,j,a',b',c',t,t',p,p',X,x',R,r',D,d',F,f',m⟩

theorem gh_both_pairs_capture {S κ U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M := M) S κ U) (c : M.Domain) :
    GhSupportAt (M := M) S κ (fun T => GhPairBelow J U T c) := by
  have one (z : M.Domain) :
      GhSupportAt (M := M) S κ (fun T => ∀ a b, GhPairCert J U a b z → GhPairCert J T a b z) := by
    by_cases p : ∃ a b, GhPairCert J U a b z
    · obtain ⟨a,b,h⟩ := p
      obtain ⟨i,ik,T,j,ab⟩ := gh_pair_capture Z lim ju h
      refine ⟨i,ik,T,j,fun d e de => ?_⟩
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z de)
      exact ab
    obtain ⟨i,ik,T,j,_⟩ := gh_support_finite Z lim ju [] (by simp)
    exact ⟨i,ik,T,j,fun a b h => (p ⟨a,b,h⟩).elim⟩
  by_cases p : ∃ a b, GhPairCert J U a b c
  · obtain ⟨a,b,h⟩ := p
    obtain ⟨i,ik,T,j,⟨A,at',ua⟩,B,bt,ub⟩ := gh_support_merge Z lim.1 (one c) (one b)
    refine ⟨i,ik,T,j,fun d e de => ?_⟩
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z de)
    exact ⟨gh_pair_cert_up Z at' (ua _ _ h),fun _ _ hit => gh_pair_cert_up Z bt (ub _ _ hit)⟩
  obtain ⟨i,ik,T,j,_⟩ := gh_support_finite Z lim ju [] (by simp)
  exact ⟨i,ik,T,j,fun a b h => (p ⟨a,b,h⟩).elim⟩

set_option maxHeartbeats 1400000 in
/-- Internal finite row capture. Neither standardness of omega nor
regularity of the limit is required. -/
theorem gh_pair_table_capture {S κ U w n H : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M := M) S κ U) (ow : M.IsOmega w) (nw : M.mem n w)
    (fn : M.IsSetFunction J H) :
    GhSupportAt (M := M) S κ (fun T => ∀ i, M.mem i n → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
  have all : ∀ k, M.mem k w →
      ∃ b, M.mem b κ ∧ ∃ L, Relative.Ja_value_d S b L ∧ ∀ i, M.mem i k →
        ∀ c, Rd_entry_d i c H → GhPairBelow J U L c := by
    apply ow.induction
    · obtainₛ D,d := ⟪k ∈ w | ∃ b ∈ κ, ∃ L, Relative.ja_value_sat_l(S,b,L) ∧
        ∀ i ∈ k, ∀ c, rd_entry0_sat_l(i,c,H) → ghPairBelow_sat_l(U,L,c)⟫ using J
      exact ⟨D,d⟩
    · intro z empty
      obtain ⟨b,bk,L,j,_⟩ := gh_support_finite Z lim ju [] (by simp)
      exact ⟨b,bk,L,j.2,fun i hi => (empty i hi).elim⟩
    intro k _ ih t succ
    obtain ⟨b,bk,L,j,lh⟩ := ih
    have old : GhSupportAt (M := M) S κ (fun V => ∀ i, M.mem i k →
        ∀ c, Rd_entry_d i c H → GhPairBelow J U V c) := ⟨b,bk,L,⟨lim.1.mem bk,j⟩,lh⟩
    have new : GhSupportAt (M := M) S κ (fun V => ∀ c, Rd_entry_d k c H → GhPairBelow J U V c) := by
      by_cases hit : ∃ c, Rd_entry_d k c H
      · obtain ⟨c,e⟩ := hit
        obtain ⟨a,ak,V,v,pa⟩ := gh_both_pairs_capture Z lim ju c
        exact ⟨a,ak,V,v,fun d ed => (fn.2 k c d e ed) ▸ pa⟩
      exact ⟨b,bk,L,⟨lim.1.mem bk,j⟩,fun c e => (hit ⟨c,e⟩).elim⟩
    obtain ⟨a,ak,V,v,⟨A,av,aa⟩,B,bv,bb⟩ := gh_support_merge Z lim.1 old new
    refine ⟨a,ak,V,v.2,fun i hi c e => ?_⟩
    rcases (succ i).mp hi with h|eq
    · exact gh_pair_below_up Z av (aa i h c e)
    have same := Z.1.eq_of_same_members i k eq
    subst i
    exact gh_pair_below_up Z bv (bb c e)
  obtain ⟨b,bk,L,j,h⟩ := all n nw
  exact ⟨b,bk,L,⟨lim.1.mem bk,j⟩,h⟩

#print axioms gh_pair_cert_read
#print axioms gh_both_pairs_capture
#print axioms gh_pair_table_capture
end UltimateL.Intro.RankMarker
