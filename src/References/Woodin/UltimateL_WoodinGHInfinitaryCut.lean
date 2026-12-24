import YesMetaZFC.SetTheory.Descriptive.Borel.Relabel
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! Uniform compression of the retained Boolean graph in the internal
model of ZF. All closures and well-foundedness arguments are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Number the retained children in increasing order of their old addresses. -/
set_predicate GhChildIndex / ghChildIndex_m (T G a b i) in M using Z.1, I :=
  ⟪∃ C τ r, (∀ c, c ∈ C ↔ c ∈ T ∧ rd_entry0_sat_l(c,a,G)) ∧
    Or_subset_rank_d(C,τ,r) ∧ rd_entry0_sat_l(b,i,r)⟫

theorem gh_infinitary_numbered {κ T G a : M.Domain} (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) :
    ∃ τ, M.IsOrdinal τ ∧
      (∀ i, M.mem i τ ↔ ∃ b, GhChildIndex Z T G a b i) ∧
      (∀ b, (M.mem b T ∧ Rd_entry_d b a G) ↔ ∃ i, GhChildIndex Z T G a b i) ∧
      (∀ b c i j, GhChildIndex Z T G a b i → GhChildIndex Z T G a c j →
        (b=c ↔ i=j) ∧ (M.mem b c ↔ M.mem i j)) := by
  obtainₛ C,cut := ⟪b ∈ T | rd_entry0_sat_l(b,a,G)⟫
  have cs : M.MemberSubset C κ := fun b bc => sub b ((cut b).mp bc).1
  obtain ⟨τ,r,h⟩ := or_subset_rank_l I Z ord cs
  have rf := h.2.1.1.1
  have eq b i : GhChildIndex Z T G a b i ↔ Rd_entry_d b i r := by
    refine ⟨?_,fun bi => ⟨C,τ,r,cut,h,bi⟩⟩
    rintro ⟨D,σ,s,sd,rank,bi⟩
    obtain rfl := Z.1.eq_of_same_members C D (fun c => (cut c).trans (sd c).symm)
    obtain ⟨j,_,bj⟩ := rf.2.2 b (rank.2.1.1.1.input_mem_of_pairMember bi)
    have same : ∀ c, M.mem c C ↔ M.mem c C ∧ M.mem c κ :=
      fun c => ⟨fun cc => ⟨cc,cs c cc⟩,And.left⟩
    exact or_subset_rank_restrict_l I Z ord same h rank bj bi ▸ bj
  refine ⟨τ,h.1,?_,?_,?_⟩
  · intro i
    constructor
    · intro it
      obtain ⟨b,_,bi⟩ := h.2.1.2 i it
      exact ⟨b,(eq b i).mpr bi⟩
    · rintro ⟨b,bi⟩
      exact rf.output_mem_of_pairMember ((eq b i).mp bi)
  · intro b
    rw [← cut]
    constructor
    · intro bc
      obtain ⟨i,_,bi⟩ := rf.2.2 b bc
      exact ⟨i,(eq b i).mpr bi⟩
    · rintro ⟨i,bi⟩
      exact rf.input_mem_of_pairMember ((eq b i).mp bi)
  · intro b c i j p q
    have bi := (eq b i).mp p
    have cj := (eq c j).mp q
    refine ⟨⟨fun e => rf.1.2 c i j (e ▸ bi) cj,fun e => h.2.1.1.2 b c j (e ▸ bi) cj⟩,?_,?_⟩
    · exact fun bc => (h.2.2 c j cj i).mpr ⟨b,rf.input_mem_of_pairMember bi,bc,bi⟩
    · intro ij
      obtain ⟨d,_,dc,di⟩ := (h.2.2 c j cj i).mp ij
      exact h.2.1.1.2 d b i di bi ▸ dc

/-- A closed region in which every child has an index below δ. -/
set_predicate GhNarrow / ghNarrow_m (T G δ U) in M using Z, Z.1, I :=
  ⟪U ⊆ T ∧ ∀ a ∈ U, ∀ b ∈ T, rd_entry0_sat_l(b,a,G) →
    b ∈ U ∧ ∃ i ∈ δ, GhChildIndex(T,G,a,b,i)⟫

/-- The first wide node, when one is needed, has its entire strict
downward closure in the same narrow region. The distinguished row
is an initial segment, so no omitted earlier child can mask a hit. -/
theorem gh_infinitary_cut {κ T G δ root : M.Domain} (ord : M.IsOrdinal κ)
    (sub : M.MemberSubset T κ) (wf : Wf_rel_d T G) (od : M.IsOrdinal δ)
    (rt : M.mem root T) :
    ∃ U, GhNarrow Z T G δ U ∧ (M.mem root U ∨
      ∃ a h, M.mem a T ∧ M.IsSetInjectionFromTo I h δ T ∧
        (∀ i b, Rd_entry_d i b h → M.mem b U ∧ Rd_entry_d b a G) ∧
        ∀ i b, Rd_entry_d i b h → ∀ c, M.mem c T → Rd_entry_d c a G →
          (M.mem c b ↔ ∃ j, M.mem j i ∧ Rd_entry_d j c h)) := by
  classical
  obtainₛ U,cut := ⟪a ∈ T | ∃ D, GhNarrow(T,G,δ,D) ∧ a ∈ D⟫
  have us : M.MemberSubset U T := fun a au => ((cut a).mp au).1
  have nu : GhNarrow Z T G δ U := by
    refine ⟨us,?_⟩
    intro a au b bt ba
    obtain ⟨_,D,nd,ad⟩ := (cut a).mp au
    obtain ⟨bd,j⟩ := nd.2 a ad b bt ba
    exact ⟨(cut b).mpr ⟨bt,D,nd,bd⟩,j⟩
  refine ⟨U,nu,?_⟩
  by_cases ru : M.mem root U
  · exact .inl ru
  right
  obtainₛ A,ca := ⟪a ∈ T | a ∉ U⟫
  obtain ⟨a,aa,min⟩ := wf A (fun b ba => ((ca b).mp ba).1) ⟨root,(ca root).mpr ⟨rt,ru⟩⟩
  obtain ⟨at',bad⟩ := (ca a).mp aa
  have small b (bt : M.mem b T) (ba : Rd_entry_d b a G) : M.mem b U :=
    Classical.byContradiction fun n => min b ((ca b).mpr ⟨bt,n⟩) ba
  obtain ⟨τ,ot,dom,ran,cmp⟩ := gh_infinitary_numbered Z (G:=G) (a:=a) ord sub
  have wide : M.MemberSubset δ τ := by
    rcases KP.ordinal_trichotomy_l K od ot with eq|lt|lt
    · exact eq ▸ fun _ => id
    · exact ot.transitive.memberSubset lt
    exfalso
    obtainₛ D,cd := ⟪U ∪ {a}⟫
    apply bad
    refine (cut a).mpr ⟨at',D,⟨fun b bd => ((cd b).mp bd).elim (us b) (fun eq => eq.symm ▸ at'),?_⟩,
      (cd a).mpr (.inr rfl)⟩
    intro b bd c ct cb
    rcases (cd b).mp bd with bu|rfl
    · obtain ⟨cu,i⟩ := nu.2 b bu c ct cb
      exact ⟨(cd c).mpr (.inl cu),i⟩
    · obtain ⟨i,p⟩ := (ran c).mp ⟨ct,cb⟩
      exact ⟨(cd c).mpr (.inl (small c ct cb)),i,od.transitive τ lt i ((dom i).mpr ⟨c,p⟩),p⟩
  obtainₛ (point) h,hf,law := ⟪i ∈ δ ↦ b ∈ T | GhChildIndex(T,G,a,b,i)⟫ using I
  case value =>
    intro i hi
    obtain ⟨b,bi⟩ := (dom i).mp (wide i hi)
    exact ⟨b,((ran b).mpr ⟨i,bi⟩).1,bi,fun c ci => (cmp b c i i bi ci).1.mpr rfl⟩
  refine ⟨a,h,at',⟨hf,fun i j b ib jb => (cmp b b i j ((law i b).mp ib).2
    ((law j b).mp jb).2).1.mp rfl⟩,?_,?_⟩
  · intro i b ib
    obtain ⟨bt,ba⟩ := (ran b).mpr ⟨i,((law i b).mp ib).2⟩
    exact ⟨small b bt ba,ba⟩
  · intro i b ib c ct ca'
    obtain ⟨hi,bi⟩ := (law i b).mp ib
    constructor
    · intro cb
      obtain ⟨j,cj⟩ := (ran c).mp ⟨ct,ca'⟩
      have ji := (cmp c b j i cj bi).2.mp cb
      exact ⟨j,ji,(law j c).mpr ⟨od.transitive i hi j ji,cj⟩⟩
    · rintro ⟨j,ji,jc⟩
      exact (cmp c b j i ((law j c).mp jc).2 bi).2.mpr ji

#print axioms gh_infinitary_cut

end UltimateL.Intro.RankMarker
