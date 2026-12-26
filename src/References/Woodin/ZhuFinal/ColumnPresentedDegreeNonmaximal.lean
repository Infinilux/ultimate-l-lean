import ColumnSuslinTotalCapture
import ColumnComparisonCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Any actual ordinal-set degree relation which is SCS is NOT a
maximal code. The stronger ordinal set has a missing lower real at
EVERY x, not merely a stationary or cofinal subset. The pointwise
ordinary Suslin witness is reflected by the actual small-model
tree rank theorem, not by assuming SCS uniformization. -/
theorem vp_presented_degree_nonmaximal {w R θ S:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sord:∀a,M.mem a S→M.IsOrdinal a)
    (degree:GhBinaryTest Z w R θ (RelLe (M:=M) S)) :
    ∃ P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x,M.mem x R→¬ RelativeIncl (M:=M) R P S x := by
  obtain ⟨l,r,coord,spl⟩:=gh_coordinates_split Z real
  obtain ⟨A,pres,read⟩:=gh_pc_not Z real ad dc th (degree coord.2.1 coord.1)
  obtain ⟨_,C,α,β,cm,oa,pos,ob,neg⟩:=gh_two_suslin_of_presented Z real ad dc th pres
  have qa x y p (pr:M.mem p R) (xr:M.mem x R) (yr:M.mem y R) (sp:GhSplit Z w p x y):
    M.mem p A↔¬RelLe S y x:=by
    have pf:=fn0_of_function_l K ((real.2 p).mp pr)
    obtain ⟨ex,ey⟩:=gh_split_eq Z real.1 (spl p pf) sp
    exact ex▸ey▸read p pf
  obtain ⟨P,po,cap⟩:=vp_suslin_total_relation_capture Z real oa pos (fun x y=>¬RelLe S y x)
    (fun p x y pr xr yr sp=>qa x y p pr xr yr sp)
      (fun x xr=>relative_degree_not_top Z real ad xr sord)
  exact ⟨P,po,fun x xr h=>by
    obtain ⟨y,yr,py,no⟩:=cap x xr
    exact no (h y yr py)⟩

/-- The native uncountable lower-seed formula compiler directly supplies
a nonmaximality witness for any ordinal packet below a presented
cardinal. It does not select a lower real representative. -/
theorem vp_presented_seed_nonmaximal {w R θ η κ z f g S:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (kc:M.IsInfiniteCardinal J w κ) (card:M.IsCardinal J η) (ke:M.mem κ η) (we:M.mem w η)
    (ps:M.MemberSubset S κ) (norm:GhPresentedNorm Z w R θ η):
    ∃ P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x,M.mem x R→¬ RelativeIncl (M:=M) R P S x :=
  vp_presented_degree_nonmaximal Z real ad dc th (fun a aS=>kc.1.1.mem (ps a aS))
    (vp_presented_seed_degree_test Z real ad dc th ze zw idx kc card ke we ps norm)

#print axioms vp_presented_degree_nonmaximal
#print axioms vp_presented_seed_nonmaximal
end UltimateL.RouteCol

