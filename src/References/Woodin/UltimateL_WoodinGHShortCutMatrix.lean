import UltimateL_WoodinGHSeedFromLocalNorm

/-! At every strict positive stage below a least bad union cardinal there
exists one homogeneously presented parameter whose relative model names a
real surjection onto that stage. Nothing is asserted at the failing cardinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem namedExactCut {w R η F o B S : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (oi : M.mem o η)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (test : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p B ↔ GhCutLess (M:=M) η F o x y)) :
    ∃ H, La_d S H ∧ ∀ x j, Rd_entry_d x j H ↔ M.mem x R ∧ M.mem j o ∧ Rd_entry_d x j F := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K rv.1).eq_l Z.1 real.1).symm
  obtain ⟨C,edge⟩ := gh_lift_tagged_relation Z k e (w:=v) (R:=r) (Y:=b) real br
  have cmp x y (xr : M.mem x R) (yr : M.mem y R) : Rd_entry_d x y (e.map C) ↔ GhCutLess (M:=M) η F o x y := by
    constructor
    · intro xy
      obtain ⟨_,_,p,pb,split⟩ := (edge x y).mp xy
      exact (test p (br _ pb) x xr y yr split).mp pb
    · intro xy
      obtain ⟨p,pr,split⟩ := gh_split_pair Z real xr yr
      exact (edge x y).mpr ⟨xr,yr,p,(test p pr x xr y yr split).mpr xy,split⟩
  obtain ⟨a',ar',ao⟩ := onto o oi
  obtain ⟨a,_ar,rfl⟩ := (e.full r a').mp ar'
  obtainₛ D,rd := ⟪x ∈ r | rd_entry0_sat_l(x,a,C)⟫ via₀ k
  have ds x : M.mem x (e.map D) ↔ M.mem x R ∧ Rd_entry_d x (e.map a) (e.map C) := by
    constructor
    · intro xd
      obtain ⟨u,ud,rfl⟩ := (e.full D _).mp xd
      obtain ⟨ur,ua⟩ := (rd u).mp ud
      exact ⟨e.mem.mpr ur,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp ua⟩
    · rintro ⟨xr,xa⟩
      obtain ⟨u,ur,rfl⟩ := (e.full r x).mp xr
      exact e.mem.mpr ((rd u).mpr ⟨ur,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mpr xa⟩)
  obtain ⟨H,collapse,exactRead⟩ := gh_initial_cut_collapse_exact Z ord fn onto oi ao cmp ds
  obtain ⟨A,f,native⟩ := wc_map_exists_l W (image_wf_reflect_l e.map e.full (collapse.well_founded_l K))
  have eq := Wc_map_d.graph_unique_l Z (wc_image_l W.1 Z.1 e.map e.inj e.full native) collapse
  exact ⟨H,eq ▸ f.property,exactRead⟩

set_predicate GhShortRow / ghShortRow_m (w r l h B β H i p) in M :=
  ⟪p ∈ B ∧ ∃ x ∈ r, ∃ y ∈ r, GhFixedSplit(w,l,h,p,x,y) ∧
    ∃ j ∈ β, rd_entry0_sat_l(x,j,H) ∧ i ∉ j⟫

theorem ghShortRow_delta {n} (w r l h B β H i p : Term n) :
    (ghShortRow_m w r l h B β H i p).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.existsMem _ (.conj (ghFixedSplit_delta ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..)))))))


set_option maxHeartbeats 1800000 in
theorem gh_one_named_cut_matrix {w R η F β B S : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (bi : M.mem β η)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (test : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p B ↔ GhCutLess (M:=M) η F β x y)) :
    ∃ U, La_d S U ∧ (∀ i p, Rd_entry_d i p U → M.mem i β ∧ M.mem p R) ∧
    ∀ i, M.mem i β → ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (Rd_entry_d i p U ↔ GhCutLess (M:=M) η F i x y) := by
  obtain ⟨H,hs,rank⟩ := namedExactCut Z real ord fn onto bi br t test
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  let vβ : L.Domain := ⟨β,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive (ord.mem bi)⟩
  let H' : L.Domain := ⟨H,hs⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K rv.1).eq_l Z.1 real.1).symm
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e (w:=v) (R:=r) real
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ghShortRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
                         (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ghShortRow_delta .. }
  let ρ : Env L 7 := ⟨fun i => [v,r,l,h,b,vβ,H'].get i,fun _ => v⟩
  obtain ⟨U,cut⟩ := gh_image_relation Z k e φ ρ vβ r
  have read i p : Rd_entry_d i p (e.map U) ↔ M.mem i β ∧ M.mem p R ∧
      GhShortRow (e.map v) R (e.map l) (e.map h) B β H i p := by
    rw [cut]
    simp only [schema_eval,φ,ghShortRow_sat_l Z.1]
    rfl
  refine ⟨e.map U,U.property,fun i p ip => ⟨((read i p).mp ip).1,((read i p).mp ip).2.1⟩,?_⟩
  intro i ib p pr x xr y yr ps
  have ob := ord.mem bi
  constructor
  · intro ip
    obtain ⟨_,_,pb,u,ur,v',vr,fixed,j,_,uj,notij⟩ := (read i p).mp ip
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 ps ((gh_fixed_split Z real clock pr ur vr).mp fixed)
    obtain ⟨j',_,xj',k',ki,yk',jk',_⟩ := (test p pr _ xr _ yr ps).mp pb
    have xj := ((rank _ j).mp uj).2.2
    obtain rfl := fn.1.2 _ j j' xj xj'
    exact ⟨_,fn.output_mem_of_pairMember xj,xj,_,ki,yk',jk',notij⟩
  · rintro ⟨j,ji,xj,k',ki,yk',jk',notij⟩
    have jb : M.mem j β := by
      rcases KP.ordinal_trichotomy_l K (ord.mem ji) (ob.mem ib) with eq|lt|gt
      · exact eq.symm ▸ ib
      · exact ob.transitive _ ib _ lt
      · exact (notij gt).elim
    have notbj (bj : M.mem β j) := KP.mem_irrefl_d K _ (ob.transitive _ jb _ bj)
    exact (read i p).mpr ⟨ib,pr,(test _ pr _ xr _ yr ps).mpr ⟨_,ji,xj,_,ki,yk',jk',notbj⟩,
      x,xr,y,yr,(gh_fixed_split Z real clock pr xr yr).mpr ps,j,jb,(rank x j).mpr ⟨xr,jb,xj⟩,notij⟩

#print axioms gh_one_named_cut_matrix
end UltimateL.Intro.RankMarker
