import UltimateL_WoodinGHWoodinProductOmega
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # The rank-bounded stages of the native varying-HOD product

These are actual sets in the ambient ZF+DC model. Their membership relation
on representatives is internally well-founded by countable completeness.
Different representatives are allowed to have a common Mostowski value. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F X Y G E w : M.Domain}

set_predicate RowHod / rowHod_m (F f) in M := ⟪∀ i p x, rd_entry0_sat_l(i,p,F) →
  rd_entry0_sat_l(i,x,f) → Ha_d[false] (p,x)⟫

set_predicate RawMem / rawMem_m (U f g) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

set_predicate RawEq / rawEq_m (U f g) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,x,g)⟫

include Z in
theorem raw_mem (u : IsFilter_d (ℳ:=M) I U) (f g : Section I F) :
    RawMem U f.graph g.graph ↔ Large I U (fun i => M.mem (val f i) (val g i)) := by
  constructor
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    obtain ⟨x,y,ix,iy,xy⟩ := a i.val hi
    simpa only [value_eq Z f ix,value_eq Z g iy] using xy
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    let j : Index I := ⟨i,u.1 A au i hi⟩
    exact ⟨_,_,val_entry f j,val_entry g j,a j hi⟩

include Z in
theorem raw_eq (u : IsFilter_d (ℳ:=M) I U) (f g : Section I F) :
    RawEq U f.graph g.graph ↔ Large I U (fun i => val f i = val g i) := by
  constructor
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    obtain ⟨t,it,jt⟩ := a i.val hi
    exact (value_eq Z f it).trans (value_eq Z g jt).symm
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    let j : Index I := ⟨i,u.1 A au i hi⟩
    exact ⟨_,val_entry f j,(a j hi).symm ▸ val_entry g j⟩

/-- A set of *all* locally HOD-valued object-functions I → X. Equality of
graphs is literal; E records membership almost everywhere. -/
structure Stage (I U F X G E : M.Domain) : Prop where
  family : ∀ f, M.mem f G ↔ Fn0_d I X f ∧ RowHod F f
  edges : ∀ f g, Rd_entry_d f g E ↔ M.mem f G ∧ M.mem g G ∧ RawMem U f g
  wf : Wf_rel_d G E

set_predicate StageFormula / stageFormula_m (I U F X G E) in M :=
  ⟪(∀ f, f ∈ G ↔ Fn0_d(I,X,f) ∧ RowHod(F,f)) ∧
    (∀ f g, rd_entry0_sat_l(f,g,E) ↔ f ∈ G ∧ g ∈ G ∧ RawMem(U,f,g)) ∧ wf_rel_sat_l(G,E)⟫

theorem stage_formula : StageFormula I U F X G E ↔ Stage I U F X G E :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.family,h.edges,h.wf⟩⟩

include Z in
theorem stage_exists (hw : M.IsOmega w) (dc : Dc_d J w) (u : Maximal_d (ℳ:=M) I U)
    (cc : Cc_d w I U) (X : M.Domain) {z : M.Domain} (hz : ∀ x, ¬M.mem x z) (zx : M.mem z X) :
    ∃ G E, Stage I U F X G E := by
  obtainₛ S,allF := ⟪I ⟶ X⟫ using J
  obtainₛ G,g := ⟪f ∈ S | RowHod(F,f)⟫
  have fam f : M.mem f G ↔ Fn0_d I X f ∧ RowHod F f := by
    exact (g f).trans ((and_congr (allF f) Iff.rfl).trans ⟨fun h => ⟨fn0_of_function_l K h.1,h.2⟩,
      fun h => ⟨fn0_function_l K h.1,h.2⟩⟩)
  obtainₛ E,_rel,er := ⟪f,g ∈ G | RawMem(U,f,g)⟫ using J
  obtainₛ c,cf,cr := ⟪I ↦ z⟫ using J via zx
  have cG := (fam c).mpr ⟨fn0_of_function_l K cf,fun i p x _ ix =>
    ((cr i x).mp ix).2.symm ▸ ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members hz)⟩
  obtain ⟨R,wf,mem⟩ := wf_membership_l Z X
  obtain ⟨m,q,C,T,rep⟩ := rp_model_exists_l J Z u.1.base_l (fun f h => ((fam f).mp h).1) ⟨c,cG⟩ R
  have well := rp_wf_l Z hw dc u.1 cc (fun _ h => h) wf rep
  refine ⟨G,E,fam,er,wf_of_map_l Z well (fn0_of_function_l K rep.map.projection) ?_⟩
  intro f g a b e fa gb
  obtain ⟨fg,gg,A,au,r⟩ := (er f g).mp e
  apply (rep.relation f g a b fa gb).mpr
  refine ⟨A,au,fun i hi => ?_⟩
  obtain ⟨x,y,ix,iy,xy⟩ := r i hi
  have xx := (((fam f).mp fg).1.bound_l ix).2
  have yx := (((fam g).mp gg).1.bound_l iy).2
  exact ⟨x,xx,y,yx,ix,iy,(mem x y).mpr ⟨xx,yx,xy⟩⟩

noncomputable def repSection (s : Stage I U F X G E) {f : M.Domain} (hf : M.mem f G) : Section I F :=
  ⟨X,f,((s.family f).mp hf).1,((s.family f).mp hf).2⟩

include Z in
theorem trim (u : IsFilter_d (ℳ:=M) I U) (f : Section I F) {z : M.Domain}
    (empty : ∀ x, ¬M.mem x z) (zx : M.mem z X) (good : Large I U (fun i => M.mem (val f i) X)) :
    ∃ g, Fn0_d I X g ∧ RowHod F g ∧ RawEq U f.graph g := by
  obtain ⟨A,au,hA⟩ := good
  obtainₛ (point) g,gf,read := ⟪i ∈ I ↦ x ∈ X | DefaultWitness(A,f.graph,z,i,x)⟫ using J
  case value =>
    intro i ii
    by_cases ia : M.mem i A
    · let j : Index I := ⟨i,ii⟩
      exact ⟨val f j,hA j ia,.inl ⟨ia,val_entry f j⟩,fun x h =>
        value_eq Z f ((h.resolve_right (fun p => p.1 ia)).2)⟩
    · exact ⟨z,zx,.inr ⟨ia,rfl⟩,fun _ h => (h.resolve_left (fun p => ia p.1)).2.symm⟩
  refine ⟨g,fn0_of_function_l K gf,fun i p x ip ix => ?_,A,au,fun i ia => ?_⟩
  · rcases ((read i x).mp ix).2 with ⟨_,v⟩ | ⟨_,rfl⟩
    · exact f.hod i p x ip v
    · exact ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members empty)
  · let j : Index I := ⟨i,u.1 A au i ia⟩
    exact ⟨val f j,val_entry f j,(read i _).mpr ⟨j.property,.inl ⟨ia,val_entry f j⟩⟩⟩

/-- In a transitive bounded stage, every member in the full product has
a representative in that same stage, even if the given representative
takes arbitrary values off the large set witnessing membership. -/
theorem stage_full (u : IsFilter_d (ℳ:=M) I U) (s : Stage I U F X G E)
    (xt : M.TransitiveSet X) {z : M.Domain} (empty : ∀ x, ¬M.mem x z) (zx : M.mem z X)
    {f : M.Domain} (fg : M.mem f G) (t : Section I F)
    (mem : (model Z u F).mem (germ u t) (germ u (repSection s fg))) :
    ∃ g, M.mem g G ∧ RawEq U t.graph g ∧ Rd_entry_d g f E := by
  let v := repSection s fg
  have low := (read_mem Z u t v).mp mem
  obtain ⟨g,gf,gh,eq⟩ := trim Z u t empty zx (large_mono low (fun i h =>
    xt _ (v.fn.bound_l (val_entry v i)).2 _ h))
  have gg := (s.family g).mpr ⟨gf,gh⟩
  let h := repSection s gg
  have same := (raw_eq Z u t h).mp eq
  refine ⟨g,gg,eq,(s.edges _ _).mpr ⟨gg,fg,(raw_mem Z u h v).mpr ?_⟩⟩
  exact large_mono (large_and u same low) (fun _ q => q.1 ▸ q.2)

#print axioms stage_exists
#print axioms stage_full
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
