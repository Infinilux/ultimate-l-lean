import UltimateL_WoodinGHLarsonBooleanSource
import YesMetaZFC.SetTheory.Ord.Code.Sequence

/-! Put a truly well-founded, ordinal-addressed Bsem graph in the
finite-cylinder, unary-complement grammar expected by Larson's local
forcing. New graph nodes carry a fixed finite tag; choosing or pruning
the target real set is not involved. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Tags 0,1,2 are respectively a node's value, the union of its
children, and the complement of that union. Tag 3 is a finite test. -/
set_predicate GhLarsonNormLiteral / ghLarsonNormLiteral_m (w t s p) in M using J :=
  ⟪∃ n, oc_seq_sat_l(w,s,n) ∧ oc_pair_sat_l(t,n,p)⟫

set_predicate GhLarsonNormOld / ghLarsonNormOld_m (t₀ t₁ t₂ a p) in M using J :=
  ⟪oc_pair_sat_l(t₀,a,p) ∨ oc_pair_sat_l(t₁,a,p) ∨ oc_pair_sat_l(t₂,a,p)⟫

set_option maxHeartbeats 3000000 in
set_predicate GhLarsonNormEdge / ghLarsonNormEdge_m (w S T H L F t₀ t₁ t₂ t₃ p q) in M using Z, Z.1, J :=
  ⟪(∃ a ∈ T, ∃ s ∈ S, oc_pair_sat_l(t₀,a,q) ∧ GhLarsonNormLiteral(w,t₃,s,p) ∧ rd_entry0_sat_l(a,s,F)) ∨
    (∃ a ∈ T, oc_pair_sat_l(t₀,a,q) ∧ oc_pair_sat_l(t₂,a,p) ∧ a ∈ L) ∨
    (∃ a ∈ T, ∃ b ∈ T, oc_pair_sat_l(t₀,a,q) ∧ oc_pair_sat_l(t₀,b,p) ∧ rd_entry0_sat_l(b,a,H) ∧
      a ∉ L ∧ (¬ ∃ s, rd_entry0_sat_l(a,s,F))) ∨
    (∃ a ∈ T, ∃ b ∈ T, oc_pair_sat_l(t₁,a,q) ∧ oc_pair_sat_l(t₀,b,p) ∧ rd_entry0_sat_l(b,a,H)) ∨
    (∃ a ∈ T, oc_pair_sat_l(t₂,a,q) ∧ oc_pair_sat_l(t₁,a,p))⟫

structure GhLarsonNormGraph (w S T H L F t₀ t₁ t₂ t₃ U E A B : M.Domain) : Prop where
  nodes : ∀ p, M.mem p U ↔
    (∃ a, M.mem a T ∧ GhLarsonNormOld Z t₀ t₁ t₂ a p) ∨
    ∃ s, M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p
  edge : ∀ p q, Rd_entry_d p q E ↔
    M.mem p U ∧ M.mem q U ∧ GhLarsonNormEdge Z w S T H L F t₀ t₁ t₂ t₃ p q
  negative : ∀ p, M.mem p A ↔ ∃ a, M.mem a T ∧ Oc_pair_d J t₂ a p
  literal : ∀ p s, Rd_entry_d p s B ↔ M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p
  literalPairs : ∀ p, M.mem p B → ∃ a s, J.Codes p a s

variable {w S T H L F t₀ t₁ t₂ t₃ U E A B : M.Domain}

private theorem larson_literal_exists (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ot₃ : M.IsOrdinal t₃) {s : M.Domain} (ss : M.mem s S) :
    ∃ p, GhLarsonNormLiteral Z w t₃ s p := by
  obtain ⟨n,nw,sf⟩ := (fs s).mp ss
  obtain ⟨d,dc⟩ := oc_seq_exists_l J Z nw
    (show M.IsOrdinalValuedSequence J s n from
      ⟨⟨hw.members_areOrdinals K n nw,sf.1,sf.2.1⟩,
        fun _ _ _ sa => (hw.isOrdinal K).mem (sf.output_mem_of_pairMember sa)⟩)
  obtain ⟨p,pc⟩ := oc_pair_exists_l J Z ot₃ (oc_seq_ordinal_l J Z dc)
  exact ⟨p,d,dc,pc⟩

private theorem larson_literal_unique {s p q : M.Domain}
    (hp : GhLarsonNormLiteral Z w t₃ s p) (hq : GhLarsonNormLiteral Z w t₃ s q) : p=q := by
  obtain ⟨a,sa,ha⟩ := hp
  obtain ⟨b,sb,hb⟩ := hq
  obtain rfl := oc_seq_unique_l J Z sa sb
  exact oc_pair_unique_l J Z ha hb

private theorem larson_literal_inj (hw : M.IsOmega w) {s t p : M.Domain}
    (hp : GhLarsonNormLiteral Z w t₃ s p) (hq : GhLarsonNormLiteral Z w t₃ t p) : s=t := by
  obtain ⟨a,sa,ha⟩ := hp
  obtain ⟨b,sb,hb⟩ := hq
  obtain rfl := (oc_pair_injective_l J Z ha hb).2
  exact oc_seq_injective_l J Z hw sa sb

private theorem larson_tag_ne {t u a b p : M.Domain}
    (ne : t≠u) (h : Oc_pair_d J t a p) (h' : Oc_pair_d J u b p) : False :=
  ne (oc_pair_injective_l J Z h h').1

private theorem larson_lit_tag_ne {t u s a p : M.Domain} (ne : t≠u)
    (h : GhLarsonNormLiteral Z w t s p) (h' : Oc_pair_d J u a p) : False := by
  obtain ⟨_,_,hp⟩ := h
  exact larson_tag_ne Z ne hp h'

include Z in
private theorem larson_set_of_ord_bounded {U : M.Domain}
    (all : ∀ a, M.mem a U → M.IsOrdinal a) : ∃ κ, M.IsOrdinal κ ∧ M.MemberSubset U κ := by
  obtainₛ P,pp := ⟪{U}⟫
  obtain ⟨κ,ok,bnd⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) P
  exact ⟨κ,ok,fun a au => bnd U ((pp U).mpr rfl) a au (all a au)⟩

private theorem norm_tag_member (g : GhLarsonNormGraph Z w S T H L F t₀ t₁ t₂ t₃ U E A B)
    {a p : M.Domain} (at' : M.mem a T) (h : GhLarsonNormOld Z t₀ t₁ t₂ a p) : M.mem p U :=
  (g.nodes p).mpr (.inl ⟨a,at',h⟩)

private theorem norm_lit_member (g : GhLarsonNormGraph Z w S T H L F t₀ t₁ t₂ t₃ U E A B)
    {s p : M.Domain} (ss : M.mem s S) (h : GhLarsonNormLiteral Z w t₃ s p) : M.mem p U :=
  (g.nodes p).mpr (.inr ⟨s,ss,h⟩)

include Z in
theorem gh_larson_norm_graph_exists {δ : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S) (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (ot₀ : M.IsOrdinal t₀) (ot₁ : M.IsOrdinal t₁) (ot₂ : M.IsOrdinal t₂) (ot₃ : M.IsOrdinal t₃) :
    ∃ U E A B κ, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧
      GhLarsonNormGraph Z w S T H L F t₀ t₁ t₂ t₃ U E A B := by
  obtainₛ P₀,p₀ := ⟪a ∈ T ↦ p | Oc_pair_d(t₀,a,p)⟫ using J
  case unique => exact fun _ _ _ _ h h' => oc_pair_unique_l J Z h h'
  case total => exact fun a ha => oc_pair_exists_l J Z ot₀ (ord.mem (sub a ha))
  obtainₛ P₁,p₁ := ⟪a ∈ T ↦ p | Oc_pair_d(t₁,a,p)⟫ using J
  case unique => exact fun _ _ _ _ h h' => oc_pair_unique_l J Z h h'
  case total => exact fun a ha => oc_pair_exists_l J Z ot₁ (ord.mem (sub a ha))
  obtainₛ P₂,p₂ := ⟪a ∈ T ↦ p | Oc_pair_d(t₂,a,p)⟫ using J
  case unique => exact fun _ _ _ _ h h' => oc_pair_unique_l J Z h h'
  case total => exact fun a ha => oc_pair_exists_l J Z ot₂ (ord.mem (sub a ha))
  obtainₛ P₃,p₃ := ⟪s ∈ S ↦ p | GhLarsonNormLiteral(w,t₃,s,p)⟫ using J
  case unique => exact fun _ _ _ _ h h' => larson_literal_unique Z h h'
  case total => exact fun _ ss => larson_literal_exists Z hw fs ot₃ ss
  obtainₛ V,vV := ⟪P₁ ∪ P₂⟫
  obtainₛ V',vV' := ⟪P₀ ∪ V⟫
  obtainₛ U,uU := ⟪V' ∪ P₃⟫
  have nodes p : M.mem p U ↔
      (∃ a, M.mem a T ∧ GhLarsonNormOld Z t₀ t₁ t₂ a p) ∨
        ∃ s, M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p := by
    refine (uU p).trans (or_congr ?_ (p₃ p))
    constructor
    · intro h
      rcases (vV' p).mp h with hp|hv
      · obtain ⟨a,ha,c⟩ := (p₀ p).mp hp
        exact ⟨a,ha,.inl c⟩
      · rcases (vV p).mp hv with hp|hp
        · obtain ⟨a,ha,c⟩ := (p₁ p).mp hp
          exact ⟨a,ha,.inr (.inl c)⟩
        · obtain ⟨a,ha,c⟩ := (p₂ p).mp hp
          exact ⟨a,ha,.inr (.inr c)⟩
    · rintro ⟨a,ha,c|c|c⟩
      · exact (vV' p).mpr (.inl ((p₀ p).mpr ⟨a,ha,c⟩))
      · exact (vV' p).mpr (.inr ((vV p).mpr (.inl ((p₁ p).mpr ⟨a,ha,c⟩))))
      · exact (vV' p).mpr (.inr ((vV p).mpr (.inr ((p₂ p).mpr ⟨a,ha,c⟩))))
  obtainₛ E,_rel,edge := ⟪p,q ∈ U | GhLarsonNormEdge(w,S,T,H,L,F,t₀,t₁,t₂,t₃,p,q)⟫ using J
  obtainₛ D,dD := ⟪U × S⟫ using J
  obtainₛ B,bB := ⟪v ∈ D | ∃ p ∈ U, ∃ s ∈ S, kpair0_sat_l(v,p,s) ∧
      GhLarsonNormLiteral(w,t₃,s,p)⟫ using J
  have row p s : Rd_entry_d p s B ↔ M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p := by
    constructor
    · rintro ⟨v,pv,vb⟩
      obtain ⟨_,a,_,b,bs,vab,h⟩ := (bB v).mp vb
      obtain ⟨rfl,rfl⟩ := J.injective pv vab
      exact ⟨bs,h⟩
    · rintro ⟨ss,h⟩
      obtain ⟨v,pv⟩ := J.total p s
      have pu := (nodes p).mpr (.inr ⟨s,ss,h⟩)
      exact ⟨v,pv,(bB v).mpr ⟨(dD v).mpr ⟨p,pu,s,ss,pv⟩,p,pu,s,ss,pv,h⟩⟩
  have all p (pu : M.mem p U) : M.IsOrdinal p := by
    rcases (nodes p).mp pu with ⟨a,_,h|h|h⟩|⟨s,_,c,sc,h⟩
    all_goals exact (oc_pair_types_l J Z h).2.2
  obtain ⟨κ,ok,bound⟩ := larson_set_of_ord_bounded Z all
  exact ⟨U,E,P₂,B,κ,ok,bound,nodes,edge,p₂,row,fun v vb => by
    obtain ⟨_,p,_,s,_,pv,_⟩ := (bB v).mp vb
    exact ⟨p,s,pv⟩⟩


/-- The four tags only need pairwise inequality and internal ordinalhood.
They will be instantiated by four successive internal naturals. -/
structure GhLarsonDistinctTags (t₀ t₁ t₂ t₃ : M.Domain) : Prop where
  ne01 : t₀≠t₁
  ne02 : t₀≠t₂
  ne03 : t₀≠t₃
  ne12 : t₁≠t₂
  ne13 : t₁≠t₃
  ne23 : t₂≠t₃

variable (g : GhLarsonNormGraph Z w S T H L F t₀ t₁ t₂ t₃ U E A B)
    (tags : GhLarsonDistinctTags (M:=M) t₀ t₁ t₂ t₃)
include g tags

private theorem norm_main_pred {a p q : M.Domain} (at' : M.mem a T) (aq : Oc_pair_d J t₀ a q) :
    Rd_entry_d p q E ↔
      (∃ s, M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p ∧ Rd_entry_d a s F) ∨
      (Oc_pair_d J t₂ a p ∧ M.mem a L) ∨
      (∃ b, M.mem b T ∧ Oc_pair_d J t₀ b p ∧ Rd_entry_d b a H ∧
        ¬ M.mem a L ∧ (¬∃ s, Rd_entry_d a s F)) := by
  constructor
  · intro pq
    rcases ((g.edge p q).mp pq).2.2 with ⟨c,_,s,ss,cq,sp,cs⟩|⟨c,_,cq,cp,cl⟩|
      ⟨c,_,b,bt,cq,bp,bc,nl,nf⟩|⟨c,_,b,_,cq,_,_⟩|⟨c,_,cq,_⟩
    · obtain rfl := (oc_pair_injective_l J Z aq cq).2
      exact .inl ⟨s,ss,sp,cs⟩
    · obtain rfl := (oc_pair_injective_l J Z aq cq).2
      exact .inr (.inl ⟨cp,cl⟩)
    · obtain rfl := (oc_pair_injective_l J Z aq cq).2
      exact .inr (.inr ⟨b,bt,bp,bc,nl,nf⟩)
    · exact (larson_tag_ne Z tags.ne01 aq cq).elim
    · exact (larson_tag_ne Z tags.ne02 aq cq).elim
  · have qu := norm_tag_member Z g at' (.inl aq)
    rintro (⟨s,ss,sp,as'⟩|⟨ap,al⟩|⟨b,bt,bp,ba,nl,nf⟩)
    · exact (g.edge p q).mpr ⟨norm_lit_member Z g ss sp,qu,.inl ⟨a,at',s,ss,aq,sp,as'⟩⟩
    · exact (g.edge p q).mpr ⟨norm_tag_member Z g at' (.inr (.inr ap)),qu,
        .inr (.inl ⟨a,at',aq,ap,al⟩)⟩
    · exact (g.edge p q).mpr ⟨norm_tag_member Z g bt (.inl bp),qu,
        .inr (.inr (.inl ⟨a,at',b,bt,aq,bp,ba,nl,nf⟩))⟩

private theorem norm_join_pred {a p q : M.Domain} (at' : M.mem a T) (aq : Oc_pair_d J t₁ a q) :
    Rd_entry_d p q E ↔ ∃ b, M.mem b T ∧ Oc_pair_d J t₀ b p ∧ Rd_entry_d b a H := by
  constructor
  · intro pq
    rcases ((g.edge p q).mp pq).2.2 with ⟨c,_,s,_,cq,_,_⟩|⟨c,_,cq,_,_⟩|
      ⟨c,_,b,_,cq,_,_,_,_⟩|⟨c,_,b,bt,cq,bp,bc⟩|⟨c,_,cq,_⟩
    · exact (larson_tag_ne Z tags.ne01 cq aq).elim
    · exact (larson_tag_ne Z tags.ne01 cq aq).elim
    · exact (larson_tag_ne Z tags.ne01 cq aq).elim
    · obtain rfl := (oc_pair_injective_l J Z aq cq).2
      exact ⟨b,bt,bp,bc⟩
    · exact (larson_tag_ne Z tags.ne12 aq cq).elim
  · rintro ⟨b,bt,bp,ba⟩
    exact (g.edge p q).mpr ⟨norm_tag_member Z g bt (.inl bp),norm_tag_member Z g at' (.inr (.inl aq)),
      .inr (.inr (.inr (.inl ⟨a,at',b,bt,aq,bp,ba⟩)))⟩

private theorem norm_neg_pred {a p q : M.Domain} (at' : M.mem a T) (aq : Oc_pair_d J t₂ a q) :
    Rd_entry_d p q E ↔ Oc_pair_d J t₁ a p := by
  constructor
  · intro pq
    rcases ((g.edge p q).mp pq).2.2 with ⟨c,_,s,_,cq,_,_⟩|⟨c,_,cq,_,_⟩|
      ⟨c,_,b,_,cq,_,_,_,_⟩|⟨c,_,b,_,cq,_,_⟩|⟨c,_,cq,cp⟩
    · exact (larson_tag_ne Z tags.ne02 cq aq).elim
    · exact (larson_tag_ne Z tags.ne02 cq aq).elim
    · exact (larson_tag_ne Z tags.ne02 cq aq).elim
    · exact (larson_tag_ne Z tags.ne12 cq aq).elim
    · obtain rfl := (oc_pair_injective_l J Z aq cq).2
      exact cp
  · intro ap
    exact (g.edge p q).mpr ⟨norm_tag_member Z g at' (.inr (.inl ap)),
      norm_tag_member Z g at' (.inr (.inr aq)),.inr (.inr (.inr (.inr ⟨a,at',aq,ap⟩)))⟩

private theorem norm_leaf_no_pred {s p q : M.Domain} (lq : GhLarsonNormLiteral Z w t₃ s q) :
    ¬Rd_entry_d p q E := by
  intro pq
  rcases ((g.edge p q).mp pq).2.2 with ⟨c,_,s,_,cq,_,_⟩|⟨c,_,cq,_,_⟩|
    ⟨c,_,b,_,cq,_,_,_,_⟩|⟨c,_,b,_,cq,_,_⟩|⟨c,_,cq,_⟩
  · exact larson_lit_tag_ne Z tags.ne03.symm lq cq
  · exact larson_lit_tag_ne Z tags.ne03.symm lq cq
  · exact larson_lit_tag_ne Z tags.ne03.symm lq cq
  · exact larson_lit_tag_ne Z tags.ne13.symm lq cq
  · exact larson_lit_tag_ne Z tags.ne23.symm lq cq

include Z in
private theorem norm_wf (wf : Wf_rel_d T H) : Wf_rel_d U E := by
  intro Y sub ne
  by_cases lit : ∃ p, M.mem p Y ∧ ∃ s, M.mem s S ∧ GhLarsonNormLiteral Z w t₃ s p
  · obtain ⟨p,py,s,_,lp⟩ := lit
    exact ⟨p,py,fun _ _ => norm_leaf_no_pred Z g tags lp⟩
  · obtainₛ D,dD := ⟪a ∈ T | ∃ p ∈ Y, GhLarsonNormOld(t₀,t₁,t₂,a,p)⟫ using J
    obtain ⟨p,py⟩ := ne
    obtain ⟨a,at',ap⟩ := ((g.nodes p).mp (sub p py)).resolve_right fun ⟨s,ss,sp⟩ => lit ⟨p,py,s,ss,sp⟩
    obtain ⟨b,bd,min⟩ := wf D (fun _ bd => ((dD _).mp bd).1) ⟨a,(dD a).mpr ⟨at',p,py,ap⟩⟩
    obtain ⟨bt,q,qy,bq⟩ := (dD b).mp bd
    have noOld {c p} (ct : M.mem c T) (py : M.mem p Y)
        (cp : Oc_pair_d J t₀ c p) (cb : Rd_entry_d c b H) : False :=
      min c ((dD c).mpr ⟨ct,p,py,.inl cp⟩) cb
    by_cases anyJoin : ∃ j, M.mem j Y ∧ Oc_pair_d J t₁ b j
    · obtain ⟨j,jy,bj⟩ := anyJoin
      refine ⟨j,jy,fun p py pj => ?_⟩
      obtain ⟨c,ct,cp,cb⟩ := (norm_join_pred Z g tags bt bj).mp pj
      exact noOld ct py cp cb
    · by_cases anyNeg : ∃ n, M.mem n Y ∧ Oc_pair_d J t₂ b n
      · obtain ⟨n,ny,bn⟩ := anyNeg
        exact ⟨n,ny,fun p py pn => anyJoin ⟨p,py,(norm_neg_pred Z g tags bt bn).mp pn⟩⟩
      · have main : Oc_pair_d J t₀ b q :=
          bq.elim id (fun h => h.elim (fun h => (anyJoin ⟨q,qy,h⟩).elim) (fun h => (anyNeg ⟨q,qy,h⟩).elim))
        refine ⟨q,qy,fun p py pq => ?_⟩
        rcases (norm_main_pred Z g tags bt main).mp pq with ⟨s,ss,sp,_⟩|⟨bp,_⟩|⟨c,ct,cp,cb,_,_⟩
        · exact lit ⟨p,py,s,ss,sp⟩
        · exact anyNeg ⟨p,py,bp⟩
        · exact noOld ct py cp cb

theorem gh_larson_norm_cylinder (hw : M.IsOmega w) {δ : M.Domain}
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) (ot₁ : M.IsOrdinal t₁) (wf : Wf_rel_d T H) :
    GhLarsonCylinderDiagram Z S U E A B := by
  refine ⟨norm_wf Z g tags wf,⟨g.literalPairs,?_⟩,?_,?_⟩
  · intro p s t ps pt
    exact larson_literal_inj Z hw ((g.literal p s).mp ps).2 ((g.literal p t).mp pt).2
  · intro p s ps
    obtain ⟨ss,sp⟩ := (g.literal p s).mp ps
    refine ⟨ss,fun pa => ?_⟩
    obtain ⟨a,_,ap⟩ := (g.negative p).mp pa
    exact larson_lit_tag_ne Z tags.ne23.symm sp ap
  · intro q qa
    obtain ⟨a,at',aq⟩ := (g.negative q).mp qa
    obtain ⟨p,ap⟩ := oc_pair_exists_l J Z ot₁ (ord.mem (sub a at'))
    refine ⟨p,norm_tag_member Z g at' (.inr (.inl ap)),(norm_neg_pred Z g tags at' aq).mpr ap,?_⟩
    intro b _ bq
    exact oc_pair_unique_l J Z ((norm_neg_pred Z g tags at' aq).mp bq) ap



omit tags in
private theorem norm_no_literal {t a p : M.Domain} (neq : t₃≠t) (ap : Oc_pair_d J t a p) :
    ¬∃ s, Rd_entry_d p s B := by
  rintro ⟨s,ps⟩
  exact larson_lit_tag_ne Z neq ((g.literal p s).mp ps).2 ap

omit tags in
private theorem norm_no_neg {t a p : M.Domain} (neq : t₂≠t) (ap : Oc_pair_d J t a p) :
    ¬M.mem p A := by
  intro pa
  obtain ⟨b,_,bp⟩ := (g.negative p).mp pa
  exact larson_tag_ne Z neq bp ap

private theorem norm_literal_val {x V s p : M.Domain}
    (code : GhLarsonCylinderDiagram Z S U E A B)
    (ev : Bsem_d J U E A B x V) (ss : M.mem s S) (sp : GhLarsonNormLiteral Z w t₃ s p) :
    M.mem p V ↔ M.MemberSubset s x :=
  bsem_leaf_l J ev code.leafFn (norm_lit_member Z g ss sp)
    (fun pa => by
      obtain ⟨a,_,ap⟩ := (g.negative p).mp pa
      exact larson_lit_tag_ne Z tags.ne23.symm sp ap)
    ((g.literal p s).mpr ⟨ss,sp⟩)

set_option maxHeartbeats 2000000 in
private theorem norm_eval_step {δ x V V' a q : M.Domain}
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (ot₀ : M.IsOrdinal t₀) (ot₁ : M.IsOrdinal t₁) (ot₂ : M.IsOrdinal t₂)
    (code : GhLarsonCylinderDiagram Z S U E A B)
    (lab : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (literalExists : ∀ s, M.mem s S → ∃ p, GhLarsonNormLiteral Z w t₃ s p)
    (ev : Bsem_d J T H L F x V) (ev' : Bsem_d J U E A B x V')
    (at' : M.mem a T) (aq : Oc_pair_d J t₀ a q)
    (below : ∀ b, M.mem b T → Rd_entry_d b a H → ∀ p, Oc_pair_d J t₀ b p →
        (M.mem p V' ↔ M.mem b V)) :
    M.mem q V' ↔ M.mem a V := by
  have joinVal j (aj : Oc_pair_d J t₁ a j) :
      M.mem j V' ↔ ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ M.mem b V := by
    refine (bsem_union_l J ev' (norm_tag_member Z g at' (.inr (.inl aj)))
      (norm_no_neg Z g tags.ne12.symm aj) (norm_no_literal Z g tags.ne13.symm aj)).trans ?_
    constructor
    · rintro ⟨p,_,pj,pv⟩
      obtain ⟨b,bt,bp,ba⟩ := (norm_join_pred Z g tags at' aj).mp pj
      exact ⟨b,bt,ba,(below b bt ba p bp).mp pv⟩
    · rintro ⟨b,bt,ba,bv⟩
      obtain ⟨p,bp⟩ := oc_pair_exists_l J Z ot₀ (ord.mem (sub b bt))
      exact ⟨p,norm_tag_member Z g bt (.inl bp),(norm_join_pred Z g tags at' aj).mpr ⟨b,bt,bp,ba⟩,
        (below b bt ba p bp).mpr bv⟩
  have negVal n (an : Oc_pair_d J t₂ a n) :
      M.mem n V' ↔ ¬∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ M.mem b V := by
    obtain ⟨j,aj⟩ := oc_pair_exists_l J Z ot₁ (ord.mem (sub a at'))
    exact (bsem_neg_l J ev' (norm_tag_member Z g at' (.inr (.inr an)))
      ((g.negative n).mpr ⟨a,at',an⟩) (norm_no_literal Z g tags.ne23.symm an)
      (norm_tag_member Z g at' (.inr (.inl aj))) ((norm_neg_pred Z g tags at' an).mpr aj)
      (fun c _ cn => oc_pair_unique_l J Z ((norm_neg_pred Z g tags at' an).mp cn) aj)).trans
      (not_congr (joinVal j aj))
  refine (bsem_union_l J ev' (norm_tag_member Z g at' (.inl aq))
      (norm_no_neg Z g tags.ne02.symm aq) (norm_no_literal Z g tags.ne03.symm aq)).trans
    (Iff.trans ?_ (bsem_node_l J ev at').symm)
  constructor
  · rintro ⟨p,_,pq,pv⟩
    rcases (norm_main_pred Z g tags at' aq).mp pq with ⟨s,ss,sp,as'⟩|⟨ap,al⟩|⟨b,bt,bp,ba,nl,nf⟩
    · exact .inl ⟨s,as',(norm_literal_val Z g tags code ev' ss sp).mp pv⟩
    · exact .inr (.inl ⟨al,(negVal p ap).mp pv⟩)
    · exact .inr (.inr ⟨⟨nl,nf⟩,b,bt,ba,(below b bt ba p bp).mp pv⟩)
  · rintro (⟨s,as',sx⟩|⟨al,no⟩|⟨⟨nl,nf⟩,b,bt,ba,bv⟩)
    · have ss := lab a s at' as'
      obtain ⟨p,sp⟩ := literalExists s ss
      exact ⟨p,norm_lit_member Z g ss sp,(norm_main_pred Z g tags at' aq).mpr (.inl ⟨s,ss,sp,as'⟩),
        (norm_literal_val Z g tags code ev' ss sp).mpr sx⟩
    · obtain ⟨p,ap⟩ := oc_pair_exists_l J Z ot₂ (ord.mem (sub a at'))
      exact ⟨p,norm_tag_member Z g at' (.inr (.inr ap)),(norm_main_pred Z g tags at' aq).mpr (.inr (.inl ⟨ap,al⟩)),
        (negVal p ap).mpr no⟩
    · obtain ⟨p,bp⟩ := oc_pair_exists_l J Z ot₀ (ord.mem (sub b bt))
      exact ⟨p,norm_tag_member Z g bt (.inl bp),
        (norm_main_pred Z g tags at' aq).mpr (.inr (.inr ⟨b,bt,bp,ba,nl,nf⟩)),
        (below b bt ba p bp).mpr bv⟩

set_option maxHeartbeats 2000000 in
theorem gh_larson_normal_truth {δ x V V' : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (ot₀ : M.IsOrdinal t₀) (ot₁ : M.IsOrdinal t₁) (ot₂ : M.IsOrdinal t₂) (ot₃ : M.IsOrdinal t₃)
    (wf : Wf_rel_d T H) (lab : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (ev : Bsem_d J T H L F x V) (ev' : Bsem_d J U E A B x V') :
    ∀ a, M.mem a T → ∀ p, Oc_pair_d J t₀ a p → (M.mem p V' ↔ M.mem a V) := by
  obtainₛ D,dD := ⟪a ∈ T | ∃ p, oc_pair_sat_l(t₀,a,p) ∧ ¬ (p ∈ V' ↔ a ∈ V)⟫ using J
  intro a at' p ap
  apply Classical.byContradiction
  intro fail
  obtain ⟨b,bd,min⟩ := wf D (fun _ bd => ((dD _).mp bd).1)
    ⟨a,(dD a).mpr ⟨at',p,ap,fail⟩⟩
  obtain ⟨bt,q,bq,bad⟩ := (dD b).mp bd
  have below c (ct : M.mem c T) (cb : Rd_entry_d c b H) s (cs : Oc_pair_d J t₀ c s) :
      M.mem s V' ↔ M.mem c V := by
    apply Classical.byContradiction
    intro diff
    exact min c ((dD c).mpr ⟨ct,s,cs,diff⟩) cb
  exact bad (norm_eval_step Z g tags ord sub ot₀ ot₁ ot₂
    (gh_larson_norm_cylinder Z g tags hw ord sub ot₁ wf)
    lab (fun _ ss => larson_literal_exists Z hw fs ot₃ ss) ev ev' bt bq below)

omit g tags in
/-- No normalization obligations are hidden in the input: many
cylinder labels may attach to one node, negative nodes may have any
number of children, and the original graph need not be a tree. -/
theorem gh_larson_normalize_boolean {δ r : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) (wf : Wf_rel_d T H)
    (lab : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S) (rt : M.mem r T) :
    ∃ κ U E A B p, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧
      GhLarsonCylinderDiagram Z S U E A B ∧ M.mem p U ∧
      ∀ x, GhLarsonNodeSat Z T H L F r x ↔ GhLarsonNodeSat Z U E A B p x := by
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨i,oi,iw⟩ := hw.1.2 o ow
  obtain ⟨j,ij,jw⟩ := hw.1.2 i iw
  obtain ⟨k,jk,kw⟩ := hw.1.2 j jw
  have wo := hw.isOrdinal K
  have oj := (wo.mem jw).transitive i ij.predecessor_mem o oi.predecessor_mem
  have ik := (wo.mem kw).transitive j jk.predecessor_mem i ij.predecessor_mem
  have ok := (wo.mem kw).transitive j jk.predecessor_mem o oj
  have neq {a b} (h : M.mem a b) : a≠b := fun p => KP.mem_irrefl_d K a (p.symm ▸ h)
  have tags : GhLarsonDistinctTags (M:=M) o i j k :=
    ⟨neq oi.predecessor_mem,neq oj,neq ok,neq ij.predecessor_mem,neq ik,neq jk.predecessor_mem⟩
  obtain ⟨U,E,A,B,κ,ok',bounded,g⟩ :=
    gh_larson_norm_graph_exists Z hw fs ord sub (wo.mem ow) (wo.mem iw) (wo.mem jw) (wo.mem kw)
  have code := gh_larson_norm_cylinder Z g tags hw ord sub (wo.mem iw) wf
  obtain ⟨p,rp⟩ := oc_pair_exists_l J Z (wo.mem ow) (ord.mem (sub r rt))
  refine ⟨κ,U,E,A,B,p,ok',bounded,code,norm_tag_member Z g rt (.inl rp),?_⟩
  intro x
  constructor
  · rintro ⟨V,ev,rv⟩
    obtain ⟨V',ev',_⟩ := bsem_exists_unique_l J Z code.wf A B x
    exact ⟨V',ev',(gh_larson_normal_truth Z g tags hw fs ord sub (wo.mem ow) (wo.mem iw) (wo.mem jw)
      (wo.mem kw) wf lab ev ev' r rt p rp).mpr rv⟩
  · rintro ⟨V',ev',pv⟩
    obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z wf L F x
    exact ⟨V,ev,(gh_larson_normal_truth Z g tags hw fs ord sub (wo.mem ow) (wo.mem iw) (wo.mem jw)
      (wo.mem kw) wf lab ev ev' r rt p rp).mp pv⟩

omit g tags in
theorem gh_larson_boolean_source_of_diagram {δ r R D : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) (wf : Wf_rel_d T H)
    (lab : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S) (rt : M.mem r T)
    (read : ∀ x, M.mem x R → (M.mem x D ↔ GhLarsonNodeSat Z T H L F r x)) :
    ∃ κ U E A B p, GhLarsonBooleanSource Z w R D κ S U E A B p := by
  obtain ⟨κ,U,E,A,B,p,ok,sub',code,pu,matchRoot⟩ :=
    gh_larson_normalize_boolean Z hw fs ord sub wf lab rt
  exact ⟨κ,U,E,A,B,p,ok,sub',fs,code,pu,fun x xr => (read x xr).trans (matchRoot x)⟩

#print axioms gh_larson_normalize_boolean
#print axioms gh_larson_boolean_source_of_diagram

end UltimateL.Intro.RankMarker
