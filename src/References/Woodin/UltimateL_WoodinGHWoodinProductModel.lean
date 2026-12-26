import UltimateL_WoodinGHWoodinProductSkolem
import YesMetaZFC.SetTheory.Filter.Extension

/-! # The varying relative-HOD product, with only internal representatives

The domain is a quotient of actual set-functions of the object model, of
arbitrary set-bounded rank. A representative's value at each coordinate must
belong to the corresponding relative HOD. Equality and membership are measured
using actual members of the internal ultrafilter, not an ultrafilter on the
meta-level powerset. The resulting membership structure is extensional: when
one row inclusion fails almost everywhere, the least local-OD witnesses of
the differences give a *single internal* member distinguishing the classes. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U P F : M.Domain}

/-- All internal sections of the family i ↦ HOD[p_i]; F graph-codes i ↦ p_i. -/
structure Section (I F : M.Domain) where
  bound : M.Domain
  graph : M.Domain
  fn : Fn0_d I bound graph
  hod : ∀ i p x, Rd_entry_d i p F → Rd_entry_d i x graph → Hb_d p x

abbrev Index (I : M.Domain) := { i : M.Domain // M.mem i I }

noncomputable def val (s : Section I F) (i : Index I) : M.Domain :=
  Classical.choose (s.fn.2.1 i.val i.property)

theorem val_entry (s : Section I F) (i : Index I) : Rd_entry_d i.val (val s i) s.graph :=
  (Classical.choose_spec (s.fn.2.1 i.val i.property)).2

include Z in
theorem value_eq (s : Section I F) {i : Index I} {x : M.Domain}
    (h : Rd_entry_d i.val x s.graph) : val s i = x :=
  (fn0_function_l K s.fn).1.2 _ _ _ (val_entry s i) h

def Large (I U : M.Domain) (p : Index I → Prop) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i : Index I, M.mem i.val A → p i

private theorem upward {a b : Index I → Prop} (h : Large I U a)
    (imp : ∀ i, a i → b i) : Large I U b :=
  let ⟨A,au,t⟩ := h
  ⟨A,au,fun i hi => imp i (t i hi)⟩

private theorem both (u : IsFilter_d (ℳ:=M) I U) {a b : Index I → Prop}
    (x : Large I U a) (y : Large I U b) : Large I U (fun i => a i ∧ b i) := by
  obtain ⟨A,au,ha⟩ := x
  obtain ⟨B,bu,hb⟩ := y
  obtain ⟨C,cu,ca,cb⟩ := u.2.2.2 A B au bu
  exact ⟨C,cu,fun i h => ⟨ha i (ca i.val h),hb i (cb i.val h)⟩⟩

def germRel (u : IsFilter_d (ℳ:=M) I U) (F : M.Domain) : Setoid (Section I F) where
  r f g := Large I U fun i => val f i = val g i
  iseqv := ⟨fun _ => ⟨I,u.2.1,fun _ _ => rfl⟩,
    fun h => upward h (fun _ e => e.symm),
    fun h k => upward (both u h k) (fun _ e => e.1.trans e.2)⟩

abbrev Germ (u : IsFilter_d (ℳ:=M) I U) (F : M.Domain) := Quotient (germRel u F)

def germ (u : IsFilter_d (ℳ:=M) I U) (f : Section I F) : Germ u F :=
  Quotient.mk (germRel u F) f

def germMem (u : IsFilter_d (ℳ:=M) I U) (x y : Germ u F) : Prop :=
  Quotient.liftOn₂ x y (fun f g => Large I U fun i => M.mem (val f i) (val g i))
    (fun f g f' g' h k => propext (by
      change Large I U (fun i => val f i = val f' i) at h
      change Large I U (fun i => val g i = val g' i) at k
      constructor
      · intro yes
        exact upward (both u yes (both u h k)) (fun _ t => t.2.1 ▸ t.2.2 ▸ t.1)
      · intro yes
        exact upward (both u yes (both u h k)) (fun _ t => t.2.1.symm ▸ t.2.2.symm ▸ t.1)))

include Z in
theorem section_nonempty (I F : M.Domain) : Nonempty (Section I F) := by
  obtainₛ z,hz := ⟪∅[M]⟫
  obtainₛ S,s := ⟪{z}⟫
  have zs := (s z).mpr rfl
  obtainₛ g,gf,read := ⟪I ↦ z⟫ using J via zs
  refine ⟨⟨S,g,fn0_of_function_l K gf,fun i p x _ ix => ?_⟩⟩
  have eq := (read i x).mp ix
  exact eq.2.symm ▸ ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members hz)

noncomputable def model (u : IsFilter_d (ℳ:=M) I U) (F : M.Domain) : Structure where
  Domain := Germ u F
  nonempty := (section_nonempty Z I F).elim fun f => ⟨germ u f⟩
  mem := germMem u

theorem read_mem (u : IsFilter_d (ℳ:=M) I U) (f g : Section I F) :
    (model Z u F).mem (germ u f) (germ u g) ↔
      Large I U (fun i => M.mem (val f i) (val g i)) := Iff.rfl

set_predicate Diff / diff_m (f g i z) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ z ∈ x ∧ z ∉ y⟫

include Z in
private theorem diff_iff (f g : Section I F) (i : Index I) (z : M.Domain) :
    Diff f.graph g.graph i.val z ↔ M.mem z (val f i) ∧ ¬M.mem z (val g i) := by
  constructor
  · rintro ⟨x,y,ix,iy,zx,nzy⟩
    exact ⟨(value_eq Z f ix).symm ▸ zx,(value_eq Z g iy).symm ▸ nzy⟩
  · rintro ⟨zx,nzy⟩
    exact ⟨_,_,val_entry f i,val_entry g i,zx,nzy⟩

include Z in
/-- A section choosing witnesses on the exact internal failure set. All selected
witnesses live in the same local HOD as the source section. Off that set the
section takes the empty set. -/
private theorem difference_section (params : Fn0_d I P F) (f g : Section I F) (A : M.Domain)
    (hit : ∀ i : Index I, M.mem i.val A → ∃ z, Diff f.graph g.graph i.val z) :
    ∃ t : Section I F, ∀ i : Index I, M.mem i.val A →
      M.mem (val t i) (val f i) ∧ ¬M.mem (val t i) (val g i) := by
  obtainₛ w,empty := ⟪∅[M]⟫
  let φ : BinarySchema 4 := ⟨closedₛ .disj (.conj (.mem (.bound 1) (.bound 2))
    (diff_m (.bound 3) (.bound 4) (.bound 1) .newest))
    (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 5)))⟩
  let η : Env M 4 := ⟨fun j => [A,f.graph,g.graph,w].get j,fun _ => I⟩
  have law i x : φ.denote η i x ↔
      M.mem i A ∧ Diff f.graph g.graph i x ∨ ¬M.mem i A ∧ x=w := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,
      diff_sat_l Z.1]
    rfl
  obtain ⟨C,s,fs,read⟩ := varying_hod_schema Z params φ η (fun i hi => by
    by_cases ia : M.mem i A
    · obtain ⟨x,h⟩ := hit ⟨i,hi⟩ ia
      exact ⟨x,(law i x).mpr (.inl ⟨ia,h⟩)⟩
    · exact ⟨w,(law i w).mpr (.inr ⟨ia,rfl⟩)⟩) (fun i _ p ip x v => by
      rcases (law i x).mp v with ⟨_,y,_,iy,_,xy,_⟩ | ⟨_,rfl⟩
      · exact ha_trans_l (f.hod i p y ip iy) xy
      · exact ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members empty))
  let t : Section I F := ⟨C,s,fs,fun i p x ip ix => (read i x ix).2 p ip⟩
  refine ⟨t,fun i ia => ?_⟩
  exact (diff_iff Z f g i (val t i)).mp
    (((law i _).mp (read i.val (val t i) (val_entry t i)).1).resolve_right (fun q => q.1 ia)).2

/-- Inclusion inside the quotient is reflected to inclusion almost everywhere.
The converse direction is not built in: its proof uses the actual varying-OD
section of symmetric-difference witnesses. -/
theorem subset_iff (params : Fn0_d I P F) (ultra : Maximal_d (ℳ:=M) I U) (f g : Section I F) :
    ((model Z ultra.1 F).MemberSubset (germ ultra.1 f) (germ ultra.1 g)) ↔
      Large I U (fun i => M.MemberSubset (val f i) (val g i)) := by
  constructor
  · intro sub
    obtainₛ A,ar := ⟪i ∈ I | ¬ ∃ z, Diff(f.graph,g.graph,i,z)⟫
    by_cases au : M.mem A U
    · refine ⟨A,au,fun i ia x xF => Classical.byContradiction (fun nx => ?_)⟩
      exact ((ar i.val).mp ia).2 ⟨x,(diff_iff Z f g i x).mpr ⟨xF,nx⟩⟩
    obtainₛ B,br := ⟪i ∈ I | i ∉ A⟫
    obtainₛ P₀,pow := ⟪𝒫(I)⟫
    have bu := (maximal_decides_d K pow ultra (fun i hi => ((ar i).mp hi).1) br).resolve_left au
    obtain ⟨t,dist⟩ := difference_section Z params f g B (fun i ib =>
      Classical.byContradiction fun no => ((br i.val).mp ib).2 ((ar i.val).mpr ⟨i.property,no⟩))
    have tf : (model Z ultra.1 F).mem (germ ultra.1 t) (germ ultra.1 f) :=
      ⟨B,bu,fun i ib => (dist i ib).1⟩
    obtain ⟨S,su,yes⟩ := sub _ tf
    obtain ⟨C,cu,cb,cs⟩ := ultra.1.2.2.2 B S bu su
    obtain ⟨i,ic⟩ := ultra.2.1 C cu
    let j : Index I := ⟨i,ultra.1.1 C cu i ic⟩
    exact ((dist j (cb i ic)).2 (yes j (cs i ic))).elim
  · intro rows q
    refine Quotient.inductionOn q (fun t => ?_)
    intro tF
    exact upward (both ultra.1 ((read_mem Z ultra.1 t f).mp tF) rows) (fun _ h => h.2 _ h.1)

theorem extensional (params : Fn0_d I P F) (ultra : Maximal_d (ℳ:=M) I U) :
    Extensional (model Z ultra.1 F) := by
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y (fun f g => ?_)
  intro same
  have a := (subset_iff Z params ultra f g).mp fun q h => (same q).mp h
  have b := (subset_iff Z params ultra g f).mp fun q h => (same q).mpr h
  exact Quotient.sound (s := germRel ultra.1 F)
    (upward (both ultra.1 a b) (fun _ h => Z.1.eq_of_same_members _ _ (fun t => ⟨h.1 t,h.2 t⟩)))

#print axioms subset_iff
#print axioms extensional
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
