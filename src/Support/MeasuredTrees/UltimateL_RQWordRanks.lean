import UltimateL_RQWordLift

/-! # Internal rank tables on tagged powers and their restrictions

Both translations use internal choice over the model's own ω. The
restriction reads values at tags. The extension fills the unused tags
and labels with a single default ordinal.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w P Y p Q S G R T L J : M.Domain}

set_predicate SameAt / sameAt_m (P k f g) in M :=
  ⟪∀ a b, fn0_sat_l(k,P,a) → kpair0_sat_l(b,k,a) →
    ∀ z, rd_entry0_sat_l(a,z,f) ↔ rd_entry0_sat_l(b,z,g)⟫

set_predicate RestrictRow / restrictRow_m (P θ L J k f) in M :=
  ⟪∃ i g X, rd_entry0_sat_l(k,i,L) ∧ rd_entry0_sat_l(i,g,J) ∧
    Rq_words_d(k,P,X) ∧ fn0_sat_l(X,θ,f) ∧ SameAt(P,k,f,g)⟫

set_predicate ExtendRow / extendRow_m (P Y θ L F i g) in M :=
  ⟪fn0_sat_l(Y,θ,g) ∧ ∀ k f, rd_entry0_sat_l(k,i,L) → rd_entry0_sat_l(k,f,F) →
    SameAt(P,k,f,g)⟫

variable (C : M.Models ZFC) {θ B F : M.Domain}
include C in
theorem restrict_table (tag : TaggedPrefix (M := M) w P Y p)
    (fl : Fn0_d (M := M) w w L) (fj : Fn0_d (M := M) w B J)
    (all : ∀ i, M.mem i w → ∀ g, Rd_entry_d (M := M) i g J → Fn0_d Y θ g) :
    ∃ D F, Fn0_d w D F ∧ ∀ k f, Rd_entry_d (M := M) k f F →
      RestrictRow (M := M) P θ L J k f := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 4 := ⟨fun i => [P,θ,L,J].get i,fun _ => w⟩
  let φ : BinarySchema 4 := {code := closedₛ
    (restrictRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)}
  have sat k f : φ.denote ρ k f ↔ RestrictRow (M := M) P θ L J k f :=
    restrictRow_sat_l Z.1 ((ρ.push k).push f)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  obtain ⟨D,F,fn,law⟩ := ZFC.collect_choice_l I C φ ρ w (by
    intro k hk
    obtain ⟨i,hi,ki⟩ := fl.2.1 k hk
    obtain ⟨g,_,ig⟩ := fj.2.1 i hi
    have fg := all i hi g ig
    obtain ⟨X,space⟩ := ZF.exists_functionSpace Z I k P
    have words := (rq_words_l Z).mpr space
    obtainₛ (point) f,ff,read := ⟪a ∈ X ↦ z ∈ θ |
      ∃ b, kpair0_sat_l(b,k,a) ∧ rd_entry0_sat_l(b,z,g)⟫ using I
    case value =>
      intro a ha
      obtain ⟨b,hb⟩ := I.total k a
      obtain ⟨z,hz,bz⟩ := fg.2.1 b (tag.1 _ _ _ hk ((words a).mp ha) hb)
      refine ⟨z,hz,⟨b,hb,bz⟩,?_⟩
      rintro z' ⟨c,hc,cz⟩
      exact unique_edge fg bz ((I.unique hc hb) ▸ cz)
    refine ⟨f,(sat k f).mpr ⟨i,g,X,ki,ig,words,fn0_of_function_l (ZF.modelsKP Z) ff,?_⟩⟩
    intro a b fa hb z
    constructor
    · intro az
      obtain ⟨_,c,hc,cz⟩ := (read a z).mp az
      exact I.unique hc hb ▸ cz
    · exact fun bz => (read a z).mpr ⟨(words a).mpr fa,b,hb,bz⟩)
  exact ⟨D,F,fn0_of_function_l (ZF.modelsKP Z) fn,fun k f e => (sat _ _).mp (law k f e)⟩

include Z in
private theorem extend_rank {k X f z₀ : M.Domain} (hz : M.mem z₀ θ)
    (hk : M.mem k w) (tag : TaggedPrefix (M := M) w P Y p)
    (words : Rq_words_d k P X) (ff : Fn0_d X θ f) :
    ∃ g, Fn0_d Y θ g ∧ SameAt (M := M) P k f g := by
  obtainₛ (point) g,fg,law := ⟪b ∈ Y ↦ z ∈ θ |
    (∃ a ∈ X, kpair0_sat_l(b,k,a) ∧ rd_entry0_sat_l(a,z,f)) ∨
    ((∀ a ∈ X, ¬ kpair0_sat_l(b,k,a)) ∧ z = z₀)⟫ using I
  case value =>
    intro b _
    by_cases hit : ∃ a, M.mem a X ∧ KPair_d M b k a
    · obtain ⟨a,ha,ba⟩ := hit
      obtain ⟨z,hz',az⟩ := ff.2.1 a ha
      refine ⟨z,hz',.inl ⟨a,ha,ba,az⟩,?_⟩
      rintro z' (⟨c,_,bc,cz⟩ | ⟨no,_⟩)
      · exact unique_edge ff az ((I.injective bc ba).2 ▸ cz)
      · exact (no a ha ba).elim
    · refine ⟨z₀,hz,.inr ⟨fun a ha ba => hit ⟨a,ha,ba⟩,rfl⟩,?_⟩
      rintro z' (⟨c,hc,bc,_⟩ | ⟨_,e⟩)
      · exact (hit ⟨c,hc,bc⟩).elim
      · exact e.symm
  refine ⟨g,fn0_of_function_l K fg,?_⟩
  intro a b fa ba z
  have ax := (words a).mpr fa
  constructor
  · exact fun az => (law b z).mpr ⟨tag.1 _ _ _ hk fa ba,.inl ⟨a,ax,ba,az⟩⟩
  · intro bz
    rcases ((law b z).mp bz).2 with ⟨c,_,bc,cz⟩ | ⟨no,_⟩
    · exact (I.injective bc ba).2 ▸ cz
    · exact (no a ax ba).elim

include C in
theorem extend_table {N : M.Domain} (hw : M.IsOmega w)
    (tag : TaggedPrefix (M := M) w P Y p) (fl : Fn0_d (M := M) w w L)
    (inj : ∀ k l i, Rd_entry_d (M := M) k i L → Rd_entry_d (M := M) l i L → k = l)
    (desc : Rq_desc_reps_d w P θ N B F) :
    ∃ D J, Fn0_d w D J ∧ ∀ i g, Rd_entry_d (M := M) i g J →
      ExtendRow (M := M) P Y θ L F i g := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨o,empty,ho⟩ := hw.1.1
  obtain ⟨f₀,_,ef⟩ := desc.function.2.1 o ho
  obtain ⟨X₀,words₀,ff₀⟩ := desc.words o f₀ ef
  have fe : Fn0_d (M := M) o P o :=
    ⟨fun q h => (empty q h).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  obtain ⟨z,hz,_⟩ := ff₀.2.1 o ((words₀ o).mpr fe)
  let ρ : Env M 5 := ⟨fun i => [P,Y,θ,L,F].get i,fun _ => w⟩
  let φ : BinarySchema 5 := {code := closedₛ
    (extendRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have sat i g : φ.denote ρ i g ↔ ExtendRow (M := M) P Y θ L F i g :=
    extendRow_sat_l Z.1 ((ρ.push i).push g)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
  obtain ⟨D,J,fn,law⟩ := ZFC.collect_choice_l I C φ ρ w (by
    intro i _
    by_cases hit : ∃ k, Rd_entry_d (M := M) k i L
    · obtain ⟨k,ki⟩ := hit
      have hk := (fl.bound_l ki).1
      obtain ⟨f,_,kf⟩ := desc.function.2.1 k hk
      obtain ⟨X,words,ff⟩ := desc.words k f kf
      obtain ⟨g,fg,same⟩ := extend_rank Z hz hk tag words ff
      refine ⟨g,(sat i g).mpr ⟨fg,?_⟩⟩
      intro l h li lh
      obtain rfl := inj _ _ _ li ki
      obtain rfl := unique_edge desc.function lh kf
      exact same
    · obtainₛ (point) g,fg,_read := ⟪b ∈ Y ↦ t ∈ θ | t = z⟫ using I
      exact ⟨g,(sat i g).mpr ⟨fn0_of_function_l (ZF.modelsKP Z) fg,
        fun k _ ki _ => (hit ⟨k,ki⟩).elim⟩⟩)
  exact ⟨D,J,fn0_of_function_l (ZF.modelsKP Z) fn,fun i g e => (sat _ _).mp (law i g e)⟩

end UltimateL.Sealing.Measure.Word
