import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
import YesMetaZFC.SetTheory.Filter.Extension

/-! # Club measures on spaces of ordinal assignments

The coloring hypothesis concerns functions into ordinals below κ.
It is used on a least failing index, so the proof in ZF does not
choose a sequence of clubs witnessing membership in the measure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal FilterZF Ideal

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ X U : M.Domain}

set_predicate GhEqual / ghEqual_m (i j) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

set_predicate GhInside / ghInside_m (a C) in M :=
  ⟪∀ i y, rd_entry0_sat_l(i,y,a) → y ∈ C⟫

set_predicate GhClubMeasure / ghClubMeasure_m (κ X U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ X ∧ ∃ C, Oc_club_d(κ,C) ∧ ∀ a ∈ X, GhInside(a,C) → a ∈ A⟫

def GhPartition (κ X : M.Domain) : Prop :=
  ∀ μ, M.mem μ κ → ∀ f, Fn0_d X μ f →
    ∃ C i, Oc_club_d κ C ∧ M.mem i μ ∧ ∀ a, M.mem a X → GhInside a C → Rd_entry_d a i f

include Z in
theorem gh_club_measure_exists (κ X : M.Domain) : ∃ U, GhClubMeasure (M := M) κ X U := by
  obtainₛ U,read := ⟪A ∈ 𝒫(X) | ∃ C, Oc_club_d(κ,C) ∧ ∀ a ∈ X, GhInside(a,C) → a ∈ A⟫
  exact ⟨U,read⟩

theorem GhInside.mono {a C D : M.Domain} (h : GhInside (M := M) a C)
    (sub : M.MemberSubset C D) : GhInside a D := fun i y iy => sub y (h i y iy)

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (rich : ∀ C, Oc_club_d (M := M) κ C → ∃ a, M.mem a X ∧ GhInside a C)
    (part : GhPartition (M := M) κ X) (law : GhClubMeasure (M := M) κ X U)

include hw wk reg rich law in
theorem gh_club_filter : IsFilter_d (ℳ := M) X U ∧ Proper_d (ℳ := M) U := by
  refine ⟨⟨fun A h => ((law A).mp h).1,?_,?_,?_⟩,?_⟩
  · exact (law X).mpr ⟨fun _ h => h,κ,oc_self_club_l reg.isLimitOrdinal,fun _ h _ => h⟩
  · intro A B ha ab bx
    obtain ⟨_,C,hc,all⟩ := (law A).mp ha
    exact (law B).mpr ⟨bx,C,hc,fun a h g => ab a (all a h g)⟩
  · intro A B ha hb
    obtain ⟨ax,C,hc,all⟩ := (law A).mp ha
    obtain ⟨_,D,hd,all'⟩ := (law B).mp hb
    obtain ⟨E,he,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
    obtainₛ Y,read := ⟪a ∈ A | a ∈ B⟫
    refine ⟨Y,(law Y).mpr ⟨fun a h => ax a ((read a).mp h).1,E,he,?_⟩,
      fun a h => ((read a).mp h).1,fun a h => ((read a).mp h).2⟩
    intro a h g
    exact (read a).mpr ⟨all a h (g.mono fun y hy => ((both y).mp hy).1),
      all' a h (g.mono fun y hy => ((both y).mp hy).2)⟩
  · intro A ha
    obtain ⟨_,C,hc,all⟩ := (law A).mp ha
    obtain ⟨a,h,g⟩ := rich C hc
    exact ⟨a,all a h g⟩

include hw wk reg rich part law in
theorem gh_club_maximal : Maximal_d (ℳ := M) X U := by
  obtain ⟨filter,proper⟩ := gh_club_filter Z hw wk reg rich law
  apply maximal_of_decides_d K filter proper
  intro A B ax eq
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtain ⟨s,suc,sw⟩ := hw.1.2 e ew
  have ne : e ≠ s := fun h => empty e (h.symm ▸ suc.predecessor_mem)
  obtainₛ (point) f,fn,read := ⟪a ∈ X ↦ i ∈ ω |
    (a ∈ A ∧ GhEqual(i,e)) ∨
    (¬ a ∈ A ∧ GhEqual(i,s))⟫ using J
  case value =>
    intro a _
    by_cases h : M.mem a A
    · exact ⟨e,ew,.inl ⟨h,rfl⟩,fun _ v => Eq.symm (v.resolve_right (fun t => t.1 h)).2⟩
    · exact ⟨s,sw,.inr ⟨h,rfl⟩,fun _ v => Eq.symm (v.resolve_left (fun t => h t.1)).2⟩
  obtain ⟨C,i,hc,_,mono⟩ := part ω wk f (fn0_of_function_l K fn)
  by_cases h : i = e
  · left
    refine (law A).mpr ⟨ax,C,hc,?_⟩
    intro a ha g
    exact ((((read a i).mp (mono a ha g)).2).resolve_right fun t => ne (h.symm.trans t.2)).1
  · right
    refine (law B).mpr ⟨fun a ha => ((eq a).mp ha).1,C,hc,?_⟩
    intro a ha g
    exact (eq a).mpr ⟨ha,(((read a i).mp (mono a ha g)).2.resolve_left fun t => h t.2).1⟩


set_predicate GhMisses / ghMisses_m (F U a i) in M :=
  ⟪∃ A ∈ U, rd_entry0_sat_l(i,A,F) ∧ ¬ a ∈ A⟫

include hw wk reg rich part law in
theorem gh_club_complete : Ed_complete_d (M := M) κ X U := by
  have proper := (gh_club_filter Z hw wk reg rich law).2
  intro μ mk F fn
  obtainₛ A,read := ⟪a ∈ X | Ed_all_d(μ,U,F,a)⟫
  refine ⟨A,?_,read⟩
  apply Classical.byContradiction
  intro bad
  have ultra := gh_club_maximal Z hw wk reg rich part law
  obtainₛ B,neg := ⟪a ∈ X | ¬ a ∈ A⟫
  obtainₛ P,pow := ⟪𝒫(X)⟫
  have sub : M.MemberSubset A X := fun a ha => ((read a).mp ha).1
  have bU := (maximal_decides_d K pow ultra sub neg).resolve_left bad
  obtain ⟨_,C,hc,no⟩ := (law B).mp bU
  obtain ⟨a,ha⟩ := proper B bU
  have miss (y) (hy : M.mem y B) : ∃ i, M.mem i μ ∧ GhMisses (M := M) F U y i := by
    obtain ⟨yx,ya⟩ := (neg y).mp hy
    apply Classical.byContradiction
    intro h
    exact ya ((read y).mpr ⟨yx,fun i hi T ht it => Classical.byContradiction
      (fun yt => h ⟨i,hi,T,ht,it,yt⟩)⟩)
  obtain ⟨j,hj,_⟩ := miss a ha
  have om := reg.isCardinal.1.mem mk
  obtainₛ (point) f,ff,spec := ⟪y ∈ X ↦ i ∈ μ |
    (y ∈ B ∧ i ∈ μ ∧ GhMisses(F,U,y,i) ∧ ∀ l ∈ i, ¬ GhMisses(F,U,y,l)) ∨
    (¬ y ∈ B ∧ GhEqual(i,j))⟫ using J
  case value =>
    intro y _
    by_cases yb : M.mem y B
    · obtainₛ L,fail := ⟪i ∈ μ | GhMisses(F,U,y,i)⟫
      obtain ⟨m,hm,h⟩ := miss y yb
      obtain ⟨i,hi,least⟩ := KP.mem_minimal_exists_d K ⟨m,(fail m).mpr ⟨hm,h⟩⟩
      obtain ⟨im,ih⟩ := (fail i).mp hi
      have minimal l li g := least l ((fail l).mpr ⟨om.transitive i im l li,g⟩) li
      refine ⟨i,im,.inl ⟨yb,im,ih,minimal⟩,?_⟩
      intro l hl
      obtain ⟨_,lm,lh,first⟩ := hl.resolve_right fun t => t.1 yb
      rcases om.compare_eq_l Z.1 lm im with eq | li | il
      · exact eq.symm
      · exact (minimal l li lh).elim
      · exact (first i il ih).elim
    · exact ⟨j,hj,.inr ⟨yb,rfl⟩,fun _ h => Eq.symm (h.resolve_left fun t => yb t.1).2⟩
  obtain ⟨D,i,hd,hi,color⟩ := part μ mk f (fn0_of_function_l K ff)
  obtain ⟨T,tu,it⟩ := fn.2.1 i hi
  obtain ⟨_,E,he,yes⟩ := (law T).mp tu
  obtain ⟨L,hl,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
  obtain ⟨N,hn,triple⟩ := oc_inter_club_l J Z hw wk reg hl he
  obtain ⟨y,hy,yn⟩ := rich N hn
  have yl := yn.mono (show M.MemberSubset N L from fun z hz => ((triple z).mp hz).1)
  have yb := no y hy (yl.mono fun z hz => ((both z).mp hz).1)
  have yi := color y hy (yl.mono fun z hz => ((both z).mp hz).2)
  obtain ⟨_,_,⟨T',_,it',nt⟩,_⟩ := ((spec y i).mp yi).2.resolve_right fun t => t.1 yb
  obtain rfl := (fn0_function_l K fn).1.2 _ _ _ it it'
  exact nt (yes y hy (yn.mono fun z hz => ((triple z).mp hz).2))

include hw wk reg rich law in
theorem gh_club_nonprincipal (active : ∀ a, M.mem a X → ∃ i y, Rd_entry_d i y a) :
    Ed_nonprincipal_d (M := M) U := by
  intro a S sing su
  obtain ⟨_,C,hc,all⟩ := (law S).mp su
  obtain ⟨b,hb,bc⟩ := rich C hc
  obtain rfl := (sing b).mp (all b hb bc)
  obtain ⟨i,y,iy⟩ := active b hb
  obtain ⟨D,hd,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal (hc.1.1 y (bc i y iy))
  obtain ⟨E,he,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
  obtain ⟨c,hc',ce⟩ := rich E he
  obtain rfl := (sing c).mp (all c hc' (ce.mono fun z hz => ((both z).mp hz).1))
  exact KP.mem_irrefl_d K y (((tail y).mp (((both y).mp (ce i y iy)).2)).2)

#print axioms gh_club_measure_exists
#print axioms GhInside.mono
#print axioms gh_club_filter
#print axioms gh_club_maximal
#print axioms gh_club_complete
#print axioms gh_club_nonprincipal
end UltimateL.Intro.RankMarker
