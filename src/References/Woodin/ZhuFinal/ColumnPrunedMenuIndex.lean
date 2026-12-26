import ColumnPrunedSingularIndex
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

def LowCellPay (φ:Formula 1 2) (S x:M.Domain):Prop:=
  Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)

structure LowDisjointCodeFamily (φ:Formula 1 2) (R cap F P:M.Domain):Prop where
  fn:M.IsSetFunctionFromTo J F cap P
  small:∀i S,Rd_entry_d i S F→∃mu,M.mem mu cap∧M.MemberSubset S mu
  nonempty:∀i S,Rd_entry_d i S F→∃x,M.mem x R∧LowCellPay φ S x
  disjoint:∀i j S T x,Rd_entry_d i S F→Rd_entry_d j T F→
      M.mem x R→LowCellPay φ S x→LowCellPay φ T x→i=j

set_predicate PrunedMenuCell / prunedMenuCell_m (F lam i S) in M :=
  ⟪∃t,kpair0_sat_l(t,lam,i)∧rd_entry0_sat_l(t,S,F)⟫

include Z in
theorem pruned_menu_cell_exists {R cap I0 X F P lam i:M.Domain}
    (menu:PrunedClockMenu Z R cap I0 X F P) (li:M.mem lam I0) (il:M.mem i lam):
    ∃S,M.mem S P∧PrunedMenuCell F lam i S:=by
  obtain ⟨t,ti⟩:=J.total lam i
  obtain ⟨S,sp,ts⟩:=menu.fn.2.2 t ((menu.domain t).mpr ⟨lam,li,i,il,ti⟩)
  exact ⟨S,sp,t,ti,ts⟩

include Z in
theorem pruned_menu_cell_unique {R cap I0 X F P lam i S T:M.Domain}
    (menu:PrunedClockMenu Z R cap I0 X F P)
    (one:PrunedMenuCell F lam i S) (two:PrunedMenuCell F lam i T):S=T:=by
  obtain ⟨t,ti,ts⟩:=one
  obtain ⟨u,ui,ut⟩:=two
  obtain rfl:=kpair_unique_l M Z.1 ti ui
  exact menu.fn.1.2 _ _ _ ts ut

include Z in
theorem pruned_regular_reindex {R cap I0 X F P:M.Domain}
    (menu:PrunedClockMenu Z R cap I0 X F P) (ci:M.mem cap I0):
    ∃G,LowDisjointCodeFamily Z prunedCellFormula R cap G P:=by
  obtainₛ (point) G,gf,gr:=⟪i∈cap ↦ S∈P | PrunedMenuCell(F,cap,i,S)⟫ using J
  case value =>
    intro i ic
    obtain ⟨S,sp,sc⟩:=pruned_menu_cell_exists Z menu ci ic
    exact ⟨S,sp,sc,fun T tc=>pruned_menu_cell_unique Z menu sc tc⟩
  refine ⟨G,gf,?_,?_,?_⟩
  · intro i S is
    obtain ⟨t,_ti,ts⟩:=((gr i S).mp is).2
    exact menu.small t S ts
  · intro i S is
    obtain ⟨t,_ti,ts⟩:=((gr i S).mp is).2
    exact menu.nonempty t S ts
  · intro i j S T x is jt xr sx tx
    obtain ⟨t,ti,ts⟩:=((gr i S).mp is).2
    obtain ⟨u,uj,ut⟩:=((gr j T).mp jt).2
    exact menu.disjoint cap i j t u S T x ti uj ts ut xr sx tx

set_predicate PrunedMenuSlot / prunedMenuSlot_m (b H i j lam k) in M :=
  ⟪∃t,rd_entry0_sat_l(i,t,b)∧kpair0_sat_l(t,j,k)∧rd_entry0_sat_l(j,lam,H)⟫

include Z in
theorem pruned_menu_slot_unique {b H i j j' lam lam' k k' A B C D:M.Domain}
    (bf:M.IsSetFunctionFromTo J b A B) (hf:M.IsSetFunctionFromTo J H C D)
    (one:PrunedMenuSlot b H i j lam k) (two:PrunedMenuSlot b H i j' lam' k'):
    j=j'∧lam=lam'∧k=k':=by
  obtain ⟨t,it,tjk,jl⟩:=one
  obtain ⟨u,iu,ujk,jl'⟩:=two
  obtain rfl:=bf.1.2 _ _ _ it iu
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M tjk ujk
  exact ⟨rfl,hf.1.2 _ _ _ jl jl',rfl⟩

include Z in
/-- Actual tag and child packet functions for all singular-schedule
indices. Both are induced from the SAME OD-selected clock menu. -/
theorem pruned_singular_rows {w R cap I0 X F P rho H:M.Domain}
    (hw:M.IsOmega w) (card:M.IsLimitCardinal J cap) (wc:M.mem w cap)
    (menu:PrunedClockMenu Z R cap I0 X F P)
    (ri:M.mem rho I0) (rc:M.mem rho cap) (hf:M.IsSetFunctionFromTo J H rho I0)
    (bound:∀i lam,Rd_entry_d i lam H→M.mem lam cap)
    (cof:∀a,M.mem a cap→∃i lam,M.mem i rho∧Rd_entry_d i lam H∧M.mem a lam):
    ∃Y b FS FT,M.IsSetBijectionFromTo J b cap Y∧
      M.IsSetFunctionFromTo J FS cap P∧M.IsSetFunctionFromTo J FT cap P∧
      (∀i S T,Rd_entry_d i S FS→Rd_entry_d i T FT→
        ∃j lam k,PrunedMenuSlot b H i j lam k∧PrunedMenuCell F rho j S∧PrunedMenuCell F lam k T)∧
      (∀i S,Rd_entry_d i S FS→∃mu,M.mem mu cap∧M.MemberSubset S mu)∧
      (∀i T,Rd_entry_d i T FT→∃mu,M.mem mu cap∧M.MemberSubset T mu):=by
  obtain ⟨Y,b,bb,yr⟩:=pruned_singular_index Z hw card wc rc hf bound cof
  have slot i (ic:M.mem i cap):∃j lam k,M.mem j rho∧M.mem lam I0∧M.mem k lam∧PrunedMenuSlot b H i j lam k:=by
    obtain ⟨t,ty,it⟩:=bb.1.1.2.2 i ic
    obtain ⟨j,jr,lam,jl,k,kl,tjk⟩:=(yr t).mp ty
    exact ⟨j,lam,k,jr,hf.output_mem_of_pairMember jl,kl,t,it,tjk,jl⟩
  obtainₛ (point) FS,fs,sr:=⟪i∈cap ↦ S∈P | ∃j lam k,
    PrunedMenuSlot(b,H,i,j,lam,k)∧PrunedMenuCell(F,rho,j,S)⟫ using J
  case value =>
    intro i ic
    obtain ⟨j,lam,k,jr,_li,_kl,sl⟩:=slot i ic
    obtain ⟨S,sp,sc⟩:=pruned_menu_cell_exists Z menu ri jr
    refine ⟨S,sp,⟨j,lam,k,sl,sc⟩,?_⟩
    rintro T ⟨j',lam',k',sl',tc⟩
    obtain ⟨rfl,_,_⟩:=pruned_menu_slot_unique Z bb.1.1 hf sl sl'
    exact pruned_menu_cell_unique Z menu sc tc
  obtainₛ (point) FT,ft,tr:=⟪i∈cap ↦ T∈P | ∃j lam k,
    PrunedMenuSlot(b,H,i,j,lam,k)∧PrunedMenuCell(F,lam,k,T)⟫ using J
  case value =>
    intro i ic
    obtain ⟨j,lam,k,_jr,li,kl,sl⟩:=slot i ic
    obtain ⟨T,tp,tc⟩:=pruned_menu_cell_exists Z menu li kl
    refine ⟨T,tp,⟨j,lam,k,sl,tc⟩,?_⟩
    rintro S ⟨j',lam',k',sl',sc⟩
    obtain ⟨_,rfl,rfl⟩:=pruned_menu_slot_unique Z bb.1.1 hf sl sl'
    exact pruned_menu_cell_unique Z menu tc sc
  refine ⟨Y,b,FS,FT,bb,fs,ft,?_,?_,?_⟩
  · intro i S T is it
    obtain ⟨j,lam,k,sl,sc⟩:=((sr i S).mp is).2
    obtain ⟨j',lam',k',sl',tc⟩:=((tr i T).mp it).2
    obtain ⟨rfl,rfl,rfl⟩:=pruned_menu_slot_unique Z bb.1.1 hf sl sl'
    exact ⟨j,lam,k,sl,sc,tc⟩
  · intro i S is
    obtain ⟨j,lam,k,_sl,t,_ti,ts⟩:=((sr i S).mp is).2
    exact menu.small t S ts
  · intro i T it
    obtain ⟨j,lam,k,_sl,t,_ti,tt⟩:=((tr i T).mp it).2
    exact menu.small t T tt
#print axioms pruned_regular_reindex
#print axioms pruned_singular_rows
end UltimateL.RouteCol
