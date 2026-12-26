import ColumnFactorOrdinalImage
import UBMaximalGenericFixedRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpOnCone / vpOnCone_m (R S f A) in M using Z.1,K :=
  ⟪∃ c∈R,∀x∈R,RelLe(S,c,x) → ∃y∈A,rd_entry0_sat_l(x,y,f)⟫
set_predicate VpCodeImage / vpCodeImage_m (R S I δ k U) in M using Z.1,K :=
  ⟪∀ a,a∈U↔ a∈δ ∧ ∃ f∈I,rd_entry0_sat_l(f,a,k) ∧ VpOnCone(R,S,f,S)⟫

include Z in
theorem vp_code_image_exists (R S I δ k : M.Domain) : ∃ U,VpCodeImage (M:=M) R S I δ k U := by
  obtainₛ U,ur := ⟪a∈δ | ∃ f∈I,rd_entry0_sat_l(f,a,k) ∧ VpOnCone(R,S,f,S)⟫
  exact ⟨U,ur⟩

theorem vp_on_cone_generic {w R S P L f γ A : M.Domain} {G : M.Domain→Prop}
    (real : Baire_d J w R) (ad : AD_d J)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (ff : M.IsSetFunctionFromTo J f R γ) (fi : VpInvariant (M:=M) S f) :
    VpOnCone (M:=M) R S f A ↔ GroundLarge G (fun x=>∃y,Rd_entry_d x y f ∧ M.mem y A) := by
  obtainₛ C,cr := ⟪x∈R | ∃ y∈A,rd_entry0_sat_l(x,y,f)⟫
  have preserve {x y} (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) (xc : M.mem x C) :
      M.mem y C := by
    obtain ⟨_,a,aA,xa⟩ := (cr x).mp xc
    obtain ⟨b,bγ,yb⟩ := ff.2.2 y yr
    have eq := Z.1.eq_of_same_members a b (fi x y a b xa yb ⟨xy,yx⟩)
    exact (cr y).mpr ⟨yr,a,aA,eq.symm ▸ yb⟩
  have inv x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
      M.mem x C ↔ M.mem y C := ⟨preserve yr xy yx,preserve xr yx xy⟩
  have cone := vp_generic_invariant_set Z real ad pc order gen (fun x xc=>((cr x).mp xc).1) inv
  refine (?_ : VpOnCone (M:=M) R S f A ↔ (∃ c,M.mem c R ∧ ∀x,M.mem x R→RelLe S c x→M.mem x C)).trans
    (cone.trans (large_truth_congr (fun p pg=>((pc p).mp (gen.proper p pg).1).1) ?_))
  · constructor
    · rintro ⟨c,cr',h⟩
      exact ⟨c,cr',fun x xr cx=>(cr x).mpr ⟨xr,h x xr cx⟩⟩
    · rintro ⟨c,cr',h⟩
      exact ⟨c,cr',fun x xr cx=>((cr x).mp (h x xr cx)).2⟩
  · intro x xr
    refine (cr x).trans ((and_iff_right xr).trans ?_)
    exact exists_congr fun _=>and_comm

#print axioms vp_code_image_exists
#print axioms vp_on_cone_generic
end UltimateL.RouteCol
