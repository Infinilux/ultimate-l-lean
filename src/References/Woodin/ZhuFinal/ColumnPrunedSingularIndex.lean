import ColumnPrunedHODMenu
import YesMetaZFC.SetTheory.Card.BoundedComparison
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Singular tag × cofinal cell indices have cardinal exactly the
*ambient* true limit cardinal cap, not only the internal HOD cardinal.
The lower estimate uses actual ambient cardinals cofinal in cap. -/
theorem pruned_singular_index {w cap rho H I0:M.Domain}
    (hw:M.IsOmega w) (card:M.IsLimitCardinal J cap) (wc:M.mem w cap)
    (rc:M.mem rho cap) (hf:M.IsSetFunctionFromTo J H rho I0)
    (bound:∀i lam,Rd_entry_d i lam H→M.mem lam cap)
    (cof:∀a,M.mem a cap→∃i lam,M.mem i rho∧Rd_entry_d i lam H∧M.mem a lam):
    ∃X b,M.IsSetBijectionFromTo J b cap X∧
      ∀t,M.mem t X↔∃j,M.mem j rho∧∃lam,Rd_entry_d j lam H∧∃i,M.mem i lam∧KPair_d M t j i:=by
  obtainₛ Y,yp:=⟪cap×cap⟫ using J
  obtainₛ X,xr:=⟪t∈Y | ∃j∈rho,∃lam∈I0,rd_entry0_sat_l(j,lam,H)∧∃i∈lam,kpair0_sat_l(t,j,i)⟫
  have read t:M.mem t X↔∃j,M.mem j rho∧∃lam,Rd_entry_d j lam H∧∃i,M.mem i lam∧KPair_d M t j i:=by
    refine (xr t).trans ⟨?_,?_⟩
    · rintro ⟨_,j,jr,lam,_li,jl,i,il,ti⟩
      exact ⟨j,jr,lam,jl,i,il,ti⟩
    · rintro ⟨j,jr,lam,jl,i,il,ti⟩
      exact ⟨(yp t).mpr ⟨j,card.1.1.transitive rho rc j jr,i,card.1.1.transitive lam (bound _ _ jl) i il,ti⟩,
        j,jr,lam,hf.output_mem_of_pairMember jl,jl,i,il,ti⟩
  have inf:M.IsInfiniteCardinal J w cap:=⟨card.1,ZF.exists_inclusionInjection Z J (card.1.1.transitive.memberSubset wc)⟩
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection Z J cap
  obtain ⟨g,gi⟩:=ZF.infinite_product_l J Z hw inf ⟨id,idi⟩ ⟨id,idi⟩ yp
  obtain ⟨f,fi⟩:=ZF.exists_inclusionInjection Z J (fun t tx=>((xr t).mp tx).1)
  have boundX:M.CardinalLessOrEqual J X cap:=ZF.exists_compositionInjection Z J fi gi
  obtain ⟨mu,b,mc,bb⟩:=ZF.bounded_cardinal_l J Z card.1.1 boundX
  have eq:mu=cap:=by
    rcases KP.ordinal_trichotomy_l K mc.1 card.1.1 with eq|lt|gt
    · exact eq
    · obtain ⟨nu,nc,ncard,mn⟩:=card.2 mu lt
      obtain ⟨j,lam,jr,jl,nl⟩:=cof nu nc
      have incl:M.MemberSubset nu lam:=(card.1.1.mem (bound _ _ jl)).transitive.memberSubset nl
      obtain ⟨v,vi⟩:=ZF.exists_inclusionInjection Z J incl
      obtainₛ (point) k,kf,kr:=⟪i∈lam ↦ t∈X | kpair0_sat_l(t,j,i)⟫ using J
      case value =>
        intro i il
        obtain ⟨t,ti⟩:=J.total j i
        exact ⟨t,(read t).mpr ⟨j,jr,lam,jl,i,il,ti⟩,ti,fun u ui=>kpair_unique_l M Z.1 ti ui⟩
      have ki:M.IsSetInjectionFromTo J k lam X:=⟨kf,fun i i' t it it'=>
        (kpair_injective_l M ((kr i t).mp it).2 ((kr i' t).mp it').2).2⟩
      obtain ⟨bb',bi⟩:=ZF.exists_inverseBijection Z J bb
      obtain ⟨u,ui⟩:=ZF.exists_compositionInjection Z J vi ki
      exact (ZF.cardinal_not_le_member_l J Z ncard mn (ZF.exists_compositionInjection Z J ui bi.1)).elim
    · exact (ZF.cardinal_not_le_member_l J Z mc gt (by
        obtain ⟨u,ui⟩:=boundX
        exact ZF.exists_compositionInjection Z J bb.1 ui)).elim
  exact ⟨X,b,eq ▸ bb,read⟩
#print axioms pruned_singular_index
end UltimateL.RouteCol
