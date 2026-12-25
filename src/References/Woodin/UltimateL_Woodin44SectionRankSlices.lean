import UltimateL_Woodin44SectionNameDomain

/-! A genuine original-model fragment of the comparison table:
if the next digit cylinder contains no positive real, every actual
leftmost node at the current length is a leaf in the actual negative
section. This applies to every ordinal witness label/tree; the finite
condition is read solely from the actual N data. Also isolate the
zero-versus-nonzero source dependence test: an exact native comparison
slice that reads a source-specific tag split would recover that tag
set in N, which cannot hold for a genuinely new set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate SectionNoNextReal / sectionNoNextReal_m (w B y m) in M :=
  ⟪∀ x ∈ B, ¬SectionDigitsAgree(w,m,x,y)⟫

theorem sectionNoNextReal_delta {k} (w B y m : Term k) :
    (sectionNoNextReal_m w B y m).IsDelta0 :=
  .forallMem _ (.neg (sectionDigitsAgree_delta ..))

include Z in
/-- A source-independent fragment of the actual section read. It
covers all tagged positive names at every length immediately below
a missing finite real cylinder, not merely the root. -/
theorem section_height_zero_of_empty_next {w Q H T R B K₀ y n m a u G : M.Domain}
    (real : Baire_d J w R) (yr : M.mem y R)
    (core : GhActualLeftCore Z w Q H T R B K₀)
    (height : SectionHeight Z w Q K₀ y G)
    (nu : M.mem n w) (mu : M.mem m w) (succ : M.SuccessorOf m n)
    (word : Fn0_d n Q a) (au : Rd_entry_d a u G)
    (emptyNext : SectionNoNextReal w B y m) :
    ∀ i, ¬ M.mem i u := by
  obtain ⟨C,S,sec,edge,wr⟩ := height
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  apply (rank_zero_iff Z wr au).mpr
  intro b bC ba
  have ak := sec.1 a ((wr.2.1 a).mpr ⟨u,au⟩)
  have bk := sec.1 b bC
  obtain ⟨k,kw,bf,bmatch⟩ := (sec.2 b bk).mp bC
  have st := ((edge.2 a b).mp ba).2.2
  have p := (tree_step_iff_l J Z real.1 nu kw (fn0_function_l K word) (fn0_function_l K bf)).mp st
  obtain rfl := p.1.eq Z.1 succ
  obtain ⟨_,x,b',xr,xb,left,hb⟩ := (core b).mp bk
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  exact emptyNext x xb ((section_match_named_prefix Z real.1 mu xf yf left.1.1 left.1.2.2 bf hb).mp bmatch)

include Z in
/-- The next-cylinder absence test is a bounded original-model
formula, with exactly the same meaning on all outer-model reals
in the image of the actual B. -/
theorem section_no_next_read_original {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) (w B y m : L.Domain) :
    SectionNoNextReal w B y m ↔
      SectionNoNextReal (e.map w) (e.map B) (e.map y) (e.map m) := by
  let ρ : Env L 4 := ⟨fun i => [w,B,y,m].get i,fun _ => w⟩
  exact (sectionNoNextReal_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l e.map e.inj e.full (sectionNoNextReal_delta ..) ρ).trans
      (sectionNoNextReal_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))

include Z in
/-- Conditional source-tag obstruction, actual true height functions.
If a comparison slice in N separates a node with a child from a leaf
according to an outer real subset, that subset must already be in N.
The hypotheses give actual source nodes and their tag naming map, not
a purported theorem that every source admits these tags. -/
theorem rank_tag_slice_recovers_set {N : Structure.{0}} (W : N.Models ZF)
    (e : FullMap N M) {R C : N.Domain} {A X S G h t₀ t₁ α β : M.Domain}
    (subA : M.MemberSubset A (e.map R))
    (wr : Wr_d J X S G) (zero : Rd_entry_d t₀ α G) (nonzero : Rd_entry_d t₁ β G)
    (leaf : ∀ c, M.mem c X → ¬ Rd_entry_d c t₀ S)
    (child : ∃ c, M.mem c X ∧ Rd_entry_d c t₁ S)
    (names : M.IsSetFunctionFromTo J h (e.map R) X)
    (tags : ∀ r : N.Domain, N.mem r R →
      (M.mem (e.map r) A → Rd_entry_d (e.map r) t₀ h) ∧
      (¬ M.mem (e.map r) A → Rd_entry_d (e.map r) t₁ h))
    (read : ∀ r : N.Domain, N.mem r R → (N.mem r C ↔
      ∃ t γ, Rd_entry_d (e.map r) t h ∧ Rd_entry_d t γ G ∧ (β=γ ∨ M.mem β γ))) :
    ∃ A₀ : N.Domain, e.map A₀=A := by
  have z := (rank_zero_iff Z wr zero).mpr leaf
  obtain ⟨c,cX,ct⟩ := child
  obtain ⟨δ,cδ⟩ := (wr.2.1 c).mp cX
  have δβ := ((wr.2.2 t₁ β nonzero).2 δ).mpr ⟨c,δ,cX,ct,cδ,.inl rfl⟩
  have different : ¬ (β=α ∨ M.mem β α) := by
    rintro (rfl|lt)
    · exact z δ δβ
    · exact z β lt
  have law r (rR : N.mem r R) : M.mem (e.map r) A ↔ ¬ N.mem r C := by
    constructor
    · intro ra rc
      obtain ⟨t,γ,rt,tγ,cmp⟩ := (read r rR).mp rc
      obtain rfl := names.1.2 _ _ _ rt ((tags r rR).1 ra)
      obtain rfl := wr.1.2 _ _ _ tγ zero
      exact different cmp
    · intro nC
      apply Classical.byContradiction
      intro na
      exact nC ((read r rR).mpr ⟨t₁,β,(tags r rR).2 na,nonzero,.inl rfl⟩)
  obtainₛ A₀,readA := ⟪r ∈ R | ¬r ∈ C⟫
  refine ⟨A₀,Z.1.eq_of_same_members _ _ (fun t => ?_)⟩
  constructor
  · intro ht
    obtain ⟨r,rA,rfl⟩ := (e.full A₀ t).mp ht
    obtain ⟨rR,nc⟩ := (readA r).mp rA
    exact (law r rR).mpr nc
  · intro ht
    obtain ⟨r,rR,rfl⟩ := (e.full R t).mp (subA t ht)
    exact e.mem.mpr ((readA r).mpr ⟨rR,(law r rR).mp ht⟩)

#print axioms section_height_zero_of_empty_next
#print axioms section_no_next_read_original
#print axioms rank_tag_slice_recovers_set
end UltimateL.Intro.RankMarker
