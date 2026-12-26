import UltimateL_WoodinGHPairMap

/-! Normalize a surjection onto the carrier. The real with coordinates
(x,f) denotes x. The real with coordinates (x,g) keeps the old value
of x. The two families are disjoint by the internal pairing convention. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhDispatch / ghDispatch_m (ω R f g F a y) in M :=
  ⟪(y ∈ R ∧ GhCodePair(ω,f,g,y,f,a)) ∨
    (∃ x ∈ R, GhCodePair(ω,f,g,x,g,a) ∧ rd_entry0_sat_l(x,y,F)) ∨
    ((¬ ∃ x ∈ R, GhCodePair(ω,f,g,x,f,a)) ∧
     (¬ ∃ x ∈ R, GhCodePair(ω,f,g,x,g,a)) ∧ rd_entry0_sat_l(a,y,F))⟫

include Z

theorem gh_index_distinct {ω f g : M.Domain} (hw : M.IsOmega ω)
    (idx : Kc_index_d J ω f g) : f ≠ g := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨d,sd,dw⟩ := hw.1.2 z zw
  have ord := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨v,pair⟩ := oc_pair_exists_l J Z (ord.mem zw) (ord.mem dw)
  obtain ⟨vf,vg⟩ := (idx.read v z d).mpr ⟨zw,dw,pair⟩
  intro eq
  have zd := (fn0_function_l (ZF.modelsKP Z) idx.snd).1.2 v z d (eq ▸ vf) vg
  exact hz z (zd.symm ▸ sd.predecessor_mem)

set_option maxHeartbeats 650000 in
theorem gh_marked_surjection {ω R f g Y F : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (all : M.MemberSubset R Y)
    (fn : M.IsSetFunctionFromTo J F R Y) (onto : M.IsSetSurjectiveOnto J F R Y) :
    ∃ G, M.IsSetFunctionFromTo J G R Y ∧ M.IsSetSurjectiveOnto J G R Y ∧
      ∀ x a, M.mem x R → GhCodePair ω f g x f a → Rd_entry_d a x G := by
  let k := ZF.modelsKP Z
  have ne := gh_index_distinct Z real.1 idx
  have rf x (xr : M.mem x R) := fn0_of_function_l k ((real.2 x).mp xr)
  obtainₛ (point) G,gf,read := ⟪a ∈ R ↦ y ∈ Y | GhDispatch(ω,R,f,g,F,a,y)⟫ using J
  case value =>
    intro a ar
    by_cases fst : ∃ x, M.mem x R ∧ GhCodePair ω f g x f a
    · obtain ⟨x,xr,xa⟩ := fst
      refine ⟨x,all x xr,.inl ⟨xr,xa⟩,?_⟩
      rintro y (⟨yr,ya⟩|⟨u,ur,ua,_⟩|⟨no,_⟩)
      · exact (gh_codePair_inj Z idx (rf x xr) idx.fst (rf y yr) idx.fst xa ya).1
      · exact (ne (gh_codePair_inj Z idx (rf x xr) idx.fst (rf u ur) idx.snd xa ua).2).elim
      · exact (no ⟨x,xr,xa⟩).elim
    by_cases snd : ∃ x, M.mem x R ∧ GhCodePair ω f g x g a
    · obtain ⟨x,xr,xa⟩ := snd
      obtain ⟨y,yy,xy⟩ := fn.2.2 x xr
      refine ⟨y,yy,.inr (.inl ⟨x,xr,xa,xy⟩),?_⟩
      rintro z (⟨zr,za⟩|⟨u,ur,ua,uz⟩|⟨_,no,_⟩)
      · exact (fst ⟨z,zr,za⟩).elim
      · have eq := (gh_codePair_inj Z idx (rf x xr) idx.snd (rf u ur) idx.snd xa ua).1
        exact fn.1.2 x y z xy (eq.symm ▸ uz)
      · exact (no ⟨x,xr,xa⟩).elim
    obtain ⟨y,yy,ay⟩ := fn.2.2 a ar
    refine ⟨y,yy,.inr (.inr ⟨fst,snd,ay⟩),?_⟩
    rintro z (⟨zr,za⟩|⟨u,ur,ua,_⟩|⟨_,_,az⟩)
    · exact (fst ⟨z,zr,za⟩).elim
    · exact (snd ⟨u,ur,ua⟩).elim
    · exact fn.1.2 a y z ay az
  refine ⟨G,gf,?_,fun x a xr xa => (read a x).mpr
    ⟨(real.2 a).mpr (fn0_function_l k xa.1),.inl ⟨xr,xa⟩⟩⟩
  intro y yy
  obtain ⟨x,xr,xy⟩ := onto y yy
  obtain ⟨a,xa⟩ := gh_codePair_exists Z real.1 idx (rf x xr) idx.snd
  have ar := (real.2 a).mpr (fn0_function_l k xa.1)
  exact ⟨a,ar,(read a y).mpr ⟨ar,.inr (.inl ⟨x,xr,xa,xy⟩)⟩⟩

#print axioms gh_index_distinct
#print axioms gh_marked_surjection
end UltimateL.Intro.RankMarker
