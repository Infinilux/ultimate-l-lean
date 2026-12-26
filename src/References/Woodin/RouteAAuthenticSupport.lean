import RouteAAuthenticTapes
/- Source restriction of cff81c52 project declarations, all original bodies. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z in
theorem gh_limit_early_support {κ S U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (top : Ja_d (M := M) S κ U) (x : M.Domain) (xu : M.mem x U) :
    ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → M.mem x T := by
  obtain ⟨b,bκ,V,vb,xv⟩ := (ja_limit_l S (ZF.models_kpi_l Z) lim top.2 x).mp xu
  exact ⟨b,bκ,fun _ _ _ sub t => ja_mono_l S (ZF.models_kpi_l Z) sub vb t.2 x xv⟩

include Z in
theorem gh_limit_early_support_two {κ S U : M.Domain} (lim : M.IsLimitOrdinal κ)
    (_top : Ja_d (M := M) S κ U) {P Q : M.Domain → Prop}
    (p : ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → P T)
    (q : ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → Q T) :
    ∃ b, M.mem b κ ∧ ∀ c T, M.mem c κ → M.MemberSubset b c →
      Ja_d (M := M) S c T → P T ∧ Q T := by
  obtain ⟨a,ak,ap⟩ := p
  obtain ⟨b,bk,bq⟩ := q
  rcases KP.ordinal_trichotomy_l K (lim.1.mem ak) (lim.1.mem bk) with e|ab|ba
  · subst b
    exact ⟨a,ak,fun c T h inc l => ⟨ap c T h inc l,bq c T h inc l⟩⟩
  · exact ⟨b,bk,fun c T h inc l =>
      ⟨ap c T h (fun y hy => inc y ((lim.1.mem bk).transitive a ab y hy)) l,bq c T h inc l⟩⟩
  exact ⟨a,ak,fun c T h inc l =>
    ⟨ap c T h inc l,bq c T h (fun y hy => inc y ((lim.1.mem ak).transitive b ba y hy)) l⟩⟩

theorem gh_pair_below_up {U T V c : M.Domain} (tv : M.MemberSubset T V)
    (h : GhPairBelow J U T c) : GhPairBelow J U V c :=
  fun a b ab => ⟨gh_pair_cert_up Z tv (h a b ab).1,
    fun d e de => gh_pair_cert_up Z tv ((h a b ab).2 d e de)⟩

theorem gh_pair_cert_ambient {T a b c : M.Domain} (h : GhPairCert J T a b c) :
    Oc_pair_d J a b c := by
  obtain ⟨_,_,_,t,_,p,_,X,_,R,_,D,_,F,_,pair,ord,order,px,pr,cf,ran⟩ := h
  exact ⟨t,p,pair,ord,X,R,order,px,D,F,pr,cf,ran⟩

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

variable {T U S κ : M.Domain}
theorem gh_step_tape_down {F H c : M.Domain}
    (h : GhStepTape Z U F H c) (save : GhPairBelow J U T c) : GhStepTape Z T F H c := by
  rcases h with ⟨b,a,r,p⟩|miss
  · exact .inl ⟨b,a,r,(save b a p).1⟩
  exact .inr miss

theorem gh_node_tape_down {c z : M.Domain}
    (h : GhNodeTape Z U c z) (save : GhPairBelow J U T z) : GhNodeTape Z T c z := by
  obtain ⟨k,p,i,j,t,hc,hp,ht,hz⟩ := h
  exact ⟨k,p,i,j,t,hc,hp,(save k t hz).2 i j ht,(save k t hz).1⟩

def GhCarries (S κ : M.Domain) (P : M.Domain → Prop) : Prop :=
  GhSupportAt (M:=M) S κ (fun L => ∀ T, M.MemberSubset L T → P T)

variable {P Q : M.Domain → Prop}

include Z in
theorem gh_carry_and (ok : M.IsOrdinal κ)
    (p : GhCarries (M:=M) S κ P) (q : GhCarries (M:=M) S κ Q) :
    GhCarries (M:=M) S κ (fun T => P T ∧ Q T) := by
  obtain ⟨b,bk,L,lev,⟨A,al,pa⟩,B,bl,qb⟩ := gh_support_merge Z ok p q
  exact ⟨b,bk,L,lev,fun T lt =>
    ⟨pa T (fun x xa => lt x (al x xa)),qb T (fun x xb => lt x (bl x xb))⟩⟩

include Z in
theorem gh_carry_finite (lim : M.IsLimitOrdinal κ) (ju : Ja_d (M:=M) S κ U)
    (l : List M.Domain) (all : ∀ x ∈ l, M.mem x U) :
    GhCarries (M:=M) S κ (fun T => ∀ x ∈ l, M.mem x T) := by
  obtain ⟨b,bk,L,lev,h⟩ := gh_support_finite Z lim ju l all
  exact ⟨b,bk,L,lev,fun _ lt x hx => lt x (h x hx)⟩

theorem gh_carry_pair {a b c : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (h : GhPairCert J U a b c) :
    GhCarries (M:=M) S κ (fun T => GhPairCert J T a b c) := by
  obtain ⟨i,ik,L,lev,q⟩ := gh_pair_capture Z lim ju h
  exact ⟨i,ik,L,lev,fun _ lt => gh_pair_cert_up Z lt q⟩

theorem gh_carry_rows {w n H : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (nw : M.mem n w)
    (fn : M.IsSetFunction J H) :
    GhCarries (M:=M) S κ (fun T => ∀ i, M.mem i n → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
  obtain ⟨b,bk,L,lev,save⟩ := gh_pair_table_capture Z lim ju ow nw fn
  exact ⟨b,bk,L,lev,fun _ lt i hi c ic => gh_pair_below_up Z lt (save i hi c ic)⟩

theorem gh_carry_sequence {w F c : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhSeqTape Z U w F c) :
    GhCarries (M:=M) S κ (fun T => GhSeqTape Z T w F c) := by
  obtain ⟨n,b,H,hu,nw,hf,hh,rows,final,hc⟩ := h
  have last : GhCarries (M:=M) S κ (fun T => GhPairBelow J U T b) := by
    obtain ⟨i,ik,L,lev,q⟩ := gh_both_pairs_capture Z lim ju b
    exact ⟨i,ik,L,lev,fun _ lt => gh_pair_below_up Z lt q⟩
  obtain ⟨i,ik,L,lev,keep⟩ := gh_carry_and Z lim.1
    (gh_carry_finite Z lim ju [H] (by simp [hu])) (gh_carry_and Z lim.1
      (gh_carry_rows Z lim ju ow nw hh.2.1) (gh_carry_and Z lim.1 last (gh_carry_pair Z lim ju hc)))
  refine ⟨i,ik,L,lev,fun T lt => ?_⟩
  obtain ⟨ht,save,bt,ct⟩ := keep T lt
  refine ⟨n,b,H,ht H (by simp),nw,hf,hh,?_,gh_step_tape_down Z final bt,ct⟩
  intro j jn y jy
  obtain ⟨G,cut,step⟩ := rows j jn y jy
  exact ⟨G,cut,gh_step_tape_down Z step (save j jn y jy)⟩

theorem gh_carry_syntax {w a z : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhSyntaxTape Z U w a z) :
    GhCarries (M:=M) S κ (fun T => GhSyntaxTape Z T w a z) := by
  obtain ⟨n,F,k,G,c,nu,fu,gu,hf,hg,rows,hc,hz⟩ := h
  obtain ⟨i,ik,L,lev,keep⟩ := gh_carry_and Z lim.1
    (gh_carry_finite Z lim ju [n,F,G] (by simp [nu,fu,gu])) (gh_carry_and Z lim.1
      (gh_carry_rows Z lim ju ow hf.2.1.1 hg.1.1) (gh_carry_and Z lim.1
        (gh_carry_sequence Z lim ju ow hc) (gh_carry_pair Z lim ju hz)))
  refine ⟨i,ik,L,lev,fun T lt => ?_⟩
  obtain ⟨objs,save,ct,zt⟩ := keep T lt
  simp only [List.forall_mem_cons] at objs
  refine ⟨n,F,k,G,c,objs.1,objs.2.1,objs.2.2.1,hf,hg,?_,ct,zt⟩
  intro r y ry
  obtain ⟨d,rd,node⟩ := rows r y ry
  exact ⟨d,rd,gh_node_tape_down Z node (save r (hg.1.input_mem_of_pairMember ry) y ry)⟩

end UltimateL.RouteAOriginal.RankMarker
