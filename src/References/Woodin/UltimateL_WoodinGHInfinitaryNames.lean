import UltimateL_WoodinGHInfinitaryCut

/-! Uniform compression of the retained Boolean graph in the internal
model of ZF. All closures and well-foundedness arguments are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Slot / slot_m (p u i v) in M using Z.1 :=
  ⟪∃ t, kpair0_sat_l(t,u,i) ∧ rd_entry0_sat_l(t,v,p)⟫

private set_predicate ClosedNames / closedNames_m (T G U δ p q h D) in M using Z, Z.1, I :=
  ⟪(∀ i ∈ δ, ∀ u a, rd_entry0_sat_l(i,u,q) → rd_entry0_sat_l(i,a,h) → rd_entry0_sat_l(u,a,D)) ∧
    (∀ u a, rd_entry0_sat_l(u,a,D) → ∀ i ∈ δ, ∀ b ∈ U, GhChildIndex(T,G,a,b,i) →
      ∀ v, Slot(p,u,i,v) → rd_entry0_sat_l(v,b,D))⟫

private set_predicate Generated / generated_m (T G U δ p q h D v b) in M using Z, Z.1, I :=
  ⟪(∃ i ∈ δ, rd_entry0_sat_l(i,v,q) ∧ rd_entry0_sat_l(i,b,h)) ∨
    (∃ u a, rd_entry0_sat_l(u,a,D) ∧ ∃ i ∈ δ, b ∈ U ∧ GhChildIndex(T,G,a,b,i) ∧ Slot(p,u,i,v))⟫

set_option maxHeartbeats 1800000 in
/-- One small system of names for all descendants of an internally
indexed family. Repeated names for a vertex are harmless. Each name
has just one value, even for nonstandard internal path lengths. -/
theorem gh_infinitary_names {κ T G U δ h w ν : M.Domain}
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (nu : GhNarrow Z T G δ U)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w ν) (size : M.CardinalLessOrEqual I δ ν)
    (fh : M.IsSetFunctionFromTo I h δ T) (inside : ∀ i a, Rd_entry_d i a h → M.mem a U) :
    ∃ D q, M.IsSetInjectionFromTo I q δ ν ∧
      (∀ u a, Rd_entry_d u a D → M.mem u ν ∧ M.mem a U) ∧
      (∀ u a b, Rd_entry_d u a D → Rd_entry_d u b D → a=b) ∧
      (∀ i u a, Rd_entry_d i u q → Rd_entry_d i a h → Rd_entry_d u a D) ∧
      ∀ u a, Rd_entry_d u a D → ∀ b, M.mem b T → Rd_entry_d b a G → ∃ v, Rd_entry_d v b D := by
  classical
  obtainₛ A,ca := ⟪δ ∪ {δ}⟫
  obtainₛ P,cp := ⟪ν × A⟫ using I
  obtain ⟨p,ip⟩ := ZF.infinite_product_l I Z hw inf (ZF.exists_inclusionInjection Z I (fun _ => id))
    (ZF.infinite_insert_l I Z hw inf size ca) cp
  obtain ⟨l,il⟩ := size
  have slots u (un : M.mem u ν) i (ia : M.mem i A) : ∃ v, M.mem v ν ∧ Slot (M:=M) p u i v := by
    obtain ⟨t,ut⟩ := I.total u i
    obtain ⟨v,vn,tv⟩ := ip.1.2.2 t ((cp t).mpr ⟨u,un,i,ia,ut⟩)
    exact ⟨v,vn,t,ut,tv⟩
  have decode {u i v u' i'} (s : Slot (M:=M) p u i v) (s' : Slot (M:=M) p u' i' v) :
      u=u' ∧ i=i' := by
    obtain ⟨t,ut,tv⟩ := s
    obtain ⟨t',ut',tv'⟩ := s'
    obtain rfl := ip.2 t t' v tv tv'
    exact kpair_injective_l M ut ut'
  have within {u i v} (s : Slot (M:=M) p u i v) : M.mem v ν := by
    obtain ⟨_,_,tv⟩ := s
    exact ip.1.output_mem_of_pairMember tv
  obtainₛ (point) q,fq,cq := ⟪i ∈ δ ↦ v ∈ ν | ∃ u, rd_entry0_sat_l(i,u,l) ∧ Slot(p,u,δ,v)⟫ using I
  case value =>
    intro i id'
    obtain ⟨u,un,iu⟩ := il.1.2.2 i id'
    obtain ⟨v,vn,s⟩ := slots u un δ ((ca δ).mpr (.inr rfl))
    refine ⟨v,vn,⟨u,iu,s⟩,?_⟩
    rintro v' ⟨u',iu',t',pr',tv'⟩
    obtain rfl := il.1.1.2 i u u' iu iu'
    obtain ⟨t,pr,tv⟩ := s
    obtain rfl := I.unique pr pr'
    exact ip.1.1.2 t v v' tv tv'
  have iq : M.IsSetInjectionFromTo I q δ ν := by
    refine ⟨fq,?_⟩
    intro i j v iv jv
    obtain ⟨_,u,iu,s⟩ := (cq i v).mp iv
    obtain ⟨_,u',ju,s'⟩ := (cq j v).mp jv
    exact il.2 i j u iu ((decode s s').1.symm ▸ ju)
  have disjoint {i v u j} (iv : Rd_entry_d i v q) (jd : M.mem j δ) (s : Slot (M:=M) p u j v) : False := by
    obtain ⟨_,_,_,s'⟩ := (cq i v).mp iv
    exact KP.mem_irrefl_d K δ ((decode s s').2 ▸ jd)
  obtainₛ X,cx := ⟪ν × U⟫ using I
  obtainₛ D,cd := ⟪t ∈ X | ∀ Y, ClosedNames(T,G,U,δ,p,q,h,Y) → t ∈ Y⟫
  have rangeD u a (ua : Rd_entry_d u a D) : M.mem u ν ∧ M.mem a U := by
    obtain ⟨t,pr,td⟩ := ua
    obtain ⟨u',un,a',au,pr'⟩ := (cx t).mp ((cd t).mp td).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ⟨un,au⟩
  have least Y (cl : ClosedNames Z T G U δ p q h Y) u a (ua : Rd_entry_d u a D) : Rd_entry_d u a Y := by
    obtain ⟨t,pr,td⟩ := ua
    exact ⟨t,pr,((cd t).mp td).2 Y cl⟩
  have introD v b (vn : M.mem v ν) (bu : M.mem b U)
      (all : ∀ Y, ClosedNames Z T G U δ p q h Y → Rd_entry_d v b Y) : Rd_entry_d v b D := by
    obtain ⟨t,pr⟩ := I.total v b
    refine ⟨t,pr,(cd t).mpr ⟨(cx t).mpr ⟨v,vn,b,bu,pr⟩,?_⟩⟩
    intro Y cl
    obtain ⟨t',pr',ty⟩ := all Y cl
    exact I.unique pr' pr ▸ ty
  have cl : ClosedNames Z T G U δ p q h D := by
    constructor
    · intro i id' u a iu ia
      exact introD u a (fq.output_mem_of_pairMember iu) (inside i a ia) (fun _ c => c.1 i id' u a iu ia)
    · intro u a ua i id' b bu bi v sv
      exact introD v b (within sv) bu (fun Y c => c.2 u a (least Y c u a ua) i id' b bu bi v sv)
  have invert v b (vb : Rd_entry_d v b D) : Generated Z T G U δ p q h D v b := by
    obtainₛ Y,cy := ⟪t ∈ D | ∃ v b, kpair0_sat_l(t,v,b) ∧ Generated(T,G,U,δ,p,q,h,D,v,b)⟫
    have law u a : Rd_entry_d u a Y ↔ Rd_entry_d u a D ∧ Generated Z T G U δ p q h D u a := by
      constructor
      · rintro ⟨t,pr,ty⟩
        obtain ⟨td,u',a',pr',g⟩ := (cy t).mp ty
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
        exact ⟨⟨t,pr,td⟩,g⟩
      · rintro ⟨⟨t,pr,td⟩,g⟩
        exact ⟨t,pr,(cy t).mpr ⟨td,u,a,pr,g⟩⟩
    apply And.right ((law v b).mp (least Y ?_ v b vb))
    constructor
    · intro i hi u a iu ia
      exact (law u a).mpr ⟨cl.1 i hi u a iu ia,.inl ⟨i,hi,iu,ia⟩⟩
    · intro u a ua i hi c cu ci t st
      have d := ((law u a).mp ua).1
      exact (law t c).mpr ⟨cl.2 u a d i hi c cu ci t st,.inr ⟨u,a,d,i,hi,cu,ci,st⟩⟩
  have unique v b (vb : Rd_entry_d v b D) : ∀ c, Rd_entry_d v c D → b=c := by
    obtainₛ Y,cy := ⟪t ∈ D | ∀ u a, kpair0_sat_l(t,u,a) → ∀ c, rd_entry0_sat_l(u,c,D) → a=c⟫
    have law u a : Rd_entry_d u a Y ↔ Rd_entry_d u a D ∧ ∀ c, Rd_entry_d u c D → a=c := by
      constructor
      · rintro ⟨t,pr,ty⟩
        obtain ⟨td,g⟩ := (cy t).mp ty
        exact ⟨⟨t,pr,td⟩,g u a pr⟩
      · rintro ⟨⟨t,pr,td⟩,g⟩
        refine ⟨t,pr,(cy t).mpr ⟨td,?_⟩⟩
        intro u' a' pr'
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
        exact g
    apply And.right ((law v b).mp (least Y ?_ v b vb))
    constructor
    · intro i hi u a iu ia
      refine (law u a).mpr ⟨cl.1 i hi u a iu ia,?_⟩
      intro c uc
      rcases invert u c uc with ⟨j,_,ju,jc⟩|⟨_,_,_,j,jd,_,_,s⟩
      · obtain rfl := iq.2 i j u iu ju
        exact fh.1.2 i a c ia jc
      · exact (disjoint iu jd s).elim
    · intro u a ua i hi c cu ci t st
      obtain ⟨d,un⟩ := (law u a).mp ua
      refine (law t c).mpr ⟨cl.2 u a d i hi c cu ci t st,?_⟩
      intro c' tc'
      rcases invert t c' tc' with ⟨j,_,jt,_⟩|⟨u',a',d',j,_,_,cj,s⟩
      · exact (disjoint jt hi st).elim
      · obtain ⟨rfl,rfl⟩ := decode st s
        obtain rfl := un a' d'
        obtain ⟨_,_,_,_,cmp⟩ := gh_infinitary_numbered Z (G:=G) (a:=a) ord sub
        exact (cmp c c' i i ci cj).1.mpr rfl
  refine ⟨D,q,iq,rangeD,fun u a b ua => unique u a ua b,
    fun i u a iu ia => cl.1 i (fq.input_mem_of_pairMember iu) u a iu ia,?_⟩
  intro u a ua b bt ba
  obtain ⟨un,au⟩ := rangeD u a ua
  obtain ⟨bu,i,hi,bi⟩ := nu.2 a au b bt ba
  obtain ⟨v,_,sv⟩ := slots u un i ((ca i).mpr (.inl hi))
  exact ⟨v,cl.2 u a ua i hi b bu bi v sv⟩

#print axioms gh_infinitary_names
end UltimateL.Intro.RankMarker
