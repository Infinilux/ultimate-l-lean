import UltimateL_WoodinGHImageCoding
import UltimateL_WoodinGHFirstUnion
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation

/-! A single truncated comparison, not a jointly named sequence of them,
recovers the rank map on its strict initial segment. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCutTagged / ghCutTagged_m (w l h Y x y) in M :=
  ⟪∃ p ∈ Y, GhFixedSplit(w,l,h,p,x,y)⟫

theorem ghCutTagged_delta {n} (w l h Y x y : Term n) :
    (ghCutTagged_m w l h Y x y).IsDelta0 := .existsMem _ (ghFixedSplit_delta ..)

theorem gh_lift_tagged_relation {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)
    {w R Y : L.Domain} (real : Baire_d J (e.map w) (e.map R))
    (sub : M.MemberSubset (e.map Y) (e.map R)) :
    ∃ C : L.Domain, ∀ x y, Rd_entry_d x y (e.map C) ↔ M.mem x (e.map R) ∧ M.mem y (e.map R) ∧
        ∃ p, M.mem p (e.map Y) ∧ GhSplit Z (e.map w) p x y := by
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e real
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ ghCutTagged_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ ghCutTagged_delta .. }
  let ρ : Env L 4 := ⟨fun i => [w,l,h,Y].get i,fun _ => w⟩
  obtain ⟨C,cut⟩ := gh_image_relation Z k e φ ρ R R
  have read x y : Rd_entry_d x y (e.map C) ↔ M.mem x (e.map R) ∧ M.mem y (e.map R) ∧
      GhCutTagged (e.map w) (e.map l) (e.map h) (e.map Y) x y := by
    rw [cut]
    simp only [schema_eval,φ,ghCutTagged_sat_l Z.1]
    rfl
  refine ⟨C,fun x y => (read x y).trans (and_congr_right fun xr => and_congr_right fun yr => ?_)⟩
  exact exists_congr fun p => and_congr_right fun pr => gh_fixed_split Z real clock (sub p pr) xr yr

theorem gh_initial_cut_collapse_exact {R η F o anchor C D : M.Domain} (ord : M.IsOrdinal η)
    (rank : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (oi : M.mem o η) (ao : Rd_entry_d anchor o F)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhCutLess (M:=M) η F o x y))
    (ds : ∀ x, M.mem x D ↔ M.mem x R ∧ Rd_entry_d x anchor C) :
    ∃ H, Wc_map_d D C o H ∧ (∀ x j, Rd_entry_d x j H ↔ M.mem x R ∧ M.mem j o ∧ Rd_entry_d x j F) := by
  have ar := rank.input_mem_of_pairMember ao
  have oo := ord.mem oi
  have dom x (xr : M.mem x R) j (xj : Rd_entry_d x j F) :
      M.mem x D ↔ M.mem j o := by
    constructor
    · intro xd
      obtain ⟨u,_,xu,v,_,av,uv,_⟩ := (cmp x anchor xr ar).mp ((ds x).mp xd).2
      exact rank.1.2 x u j xu xj ▸ rank.1.2 anchor v o av ao ▸ uv
    · intro jo
      exact (ds x).mpr ⟨xr,(cmp x anchor xr ar).mpr
        ⟨j,rank.output_mem_of_pairMember xj,xj,o,oi,ao,jo,fun oj =>
          KP.mem_irrefl_d K _ (oo.transitive _ jo _ oj)⟩⟩
  obtainₛ (point) H,fn,read := ⟪x ∈ D ↦ j ∈ o | rd_entry0_sat_l(x,j,F)⟫ using J
  case value =>
    intro x xd
    have xr := ((ds x).mp xd).1
    obtain ⟨j,_,xj⟩ := rank.2.2 x xr
    exact ⟨j,(dom x xr j xj).mp xd,xj,fun u hu => rank.1.2 x j u xj hu⟩
  have source x j (xj : Rd_entry_d x j H) : Rd_entry_d x j F := ((read x j).mp xj).2
  have hit j (jo : M.mem j o) : ∃ x, M.mem x D ∧ Rd_entry_d x j H := by
    obtain ⟨x,xr,xj⟩ := onto _ (ord.transitive _ oi _ jo)
    have xd := (dom x xr j xj).mpr jo
    exact ⟨x,xd,(read x j).mpr ⟨xd,xj⟩⟩
  refine ⟨H,⟨oo.transitive,fn0_of_function_l K fn,hit,?_⟩,?_⟩
  case refine_2 =>
    intro x j
    exact (read x j).trans ⟨fun h => ⟨((ds x).mp h.1).1,
      (dom x ((ds x).mp h.1).1 j h.2).mp h.1,h.2⟩,
      fun h => ⟨(dom x h.1 j h.2.2).mpr h.2.1,h.2.2⟩⟩
  intro a ad i _ ai j jo
  constructor
  · intro ji
    obtain ⟨b,bd,bj⟩ := hit j jo
    exact ⟨b,bd,(cmp b a ((ds b).mp bd).1 ((ds a).mp ad).1).mpr
      ⟨j,rank.output_mem_of_pairMember (source b j bj),source b j bj,
       i,rank.output_mem_of_pairMember (source a i ai),source a i ai,ji,
       fun oj => KP.mem_irrefl_d K _ (oo.transitive _ jo _ oj)⟩,bj⟩
  · rintro ⟨b,bd,ba,bj⟩
    obtain ⟨u,_,bu,v,_,av,uv,_⟩ := (cmp b a ((ds b).mp bd).1 ((ds a).mp ad).1).mp ba
    exact rank.1.2 b u j bu (source b j bj) ▸ rank.1.2 a v i av (source a i ai) ▸ uv

#print axioms gh_lift_tagged_relation
theorem gh_initial_cut_collapse {R η F o anchor C D : M.Domain} (ord : M.IsOrdinal η)
    (rank : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (oi : M.mem o η) (ao : Rd_entry_d anchor o F)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhCutLess (M:=M) η F o x y))
    (ds : ∀ x, M.mem x D ↔ M.mem x R ∧ Rd_entry_d x anchor C) :
    ∃ H, Wc_map_d D C o H := by
  obtain ⟨H,h,_⟩ := gh_initial_cut_collapse_exact Z ord rank onto oi ao cmp ds
  exact ⟨H,h⟩

#print axioms gh_initial_cut_collapse_exact
#print axioms gh_initial_cut_collapse
end UltimateL.Intro.RankMarker
