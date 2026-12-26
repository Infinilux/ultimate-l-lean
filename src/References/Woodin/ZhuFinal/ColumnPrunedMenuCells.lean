import ColumnPrunedMenuIndex
import ColumnZhuPairPayoff
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- The actual menu yields delta many pairwise disjoint nonempty low
codes, in both the regular and singular clock cases. In the singular
case each code represents a tag cell times a child cell. -/
theorem pruned_menu_disjoint_codes {w R cap I0 X F P:M.Domain}
    (real:Baire_d J w R) (card:M.IsLimitCardinal J cap) (wc:M.mem w cap)
    (menu:PrunedClockMenu Z R cap I0 X F P):
    ∃φ:Formula 1 2,φ.FreeClosed∧∃G Q,LowDisjointCodeFamily Z φ R cap G Q:=by
  rcases menu.schedule with ci|⟨rho,H,ri,rc,hf,bound,cof⟩
  · obtain ⟨G,gg⟩:=pruned_regular_reindex Z menu ci
    exact ⟨prunedCellFormula,pruned_cell_formula_closed,G,P,gg⟩
  obtain ⟨_Y,b,FS,FT,bb,fs,ft,rows,sSmall,tSmall⟩:=pruned_singular_rows Z real.1 card wc menu ri rc hf bound cof
  obtain ⟨G,Q,gg,small,packets⟩:=vp_pair_packet_family Z real.1 card wc fs ft sSmall tSmall
  let φ:=vpPairPay_m prunedCellFormula prunedCellFormula
  have cl:φ.FreeClosed:=vpPairPay_closed prunedCellFormula prunedCellFormula pruned_cell_formula_closed pruned_cell_formula_closed
  have read {C S T t x y:M.Domain} (tr:M.mem t R) (sp:GhSplit Z w t x y) (packet:VpPairPacket Z C S T):
      LowCellPay φ C t↔PrunedCellPay S x∧PrunedCellPay T y:=
    vp_pair_payoff_exact Z real tr sp packet prunedCellFormula prunedCellFormula
      pruned_cell_formula_closed pruned_cell_formula_closed
  refine ⟨φ,cl,G,Q,gg,small,?_,?_⟩
  · intro i C ic
    have ii:=gg.input_mem_of_pairMember ic
    obtain ⟨S,_sp,is⟩:=fs.2.2 i ii
    obtain ⟨T,_tp,it⟩:=ft.2.2 i ii
    obtain ⟨_j,_lam,_k,_sl,sc,tc⟩:=rows i S T is it
    obtain ⟨t,_tj,ts⟩:=sc
    obtain ⟨u,_uk,ut⟩:=tc
    obtain ⟨x,xr,xs⟩:=menu.nonempty t S ts
    obtain ⟨y,yr,yt⟩:=menu.nonempty u T ut
    obtain ⟨r,rr,sp⟩:=gh_split_pair Z real xr yr
    exact ⟨r,rr,(read rr sp (packets i S T C is it ic)).mpr ⟨xs,yt⟩⟩
  · intro i i' C C' r ic ic' rr hit hit'
    obtain ⟨L,O,ck⟩:=gh_clock_exists Z real.1
    obtain ⟨x,xf,rx⟩:=re_exists_l J Z ck.turns.left.1 ((real.2 r).mp rr)
    obtain ⟨y,yf,ry⟩:=re_exists_l J Z ck.turns.right.1 ((real.2 r).mp rr)
    have sp:GhSplit Z w r x y:=⟨L,O,⟨ck.turns.left.1,ck.turns.right.1,ck.left_read,ck.right_read⟩,rx,ry⟩
    have xr: M.mem x R:=(real.2 x).mpr xf
    have yr: M.mem y R:=(real.2 y).mpr yf
    obtain ⟨S,_sp,is⟩:=fs.2.2 i (gg.input_mem_of_pairMember ic)
    obtain ⟨T,_tp,it⟩:=ft.2.2 i (gg.input_mem_of_pairMember ic)
    obtain ⟨S',_sp',is'⟩:=fs.2.2 i' (gg.input_mem_of_pairMember ic')
    obtain ⟨T',_tp',it'⟩:=ft.2.2 i' (gg.input_mem_of_pairMember ic')
    obtain ⟨j,lam,k,sl,sc,tc⟩:=rows i S T is it
    obtain ⟨t,tj,ts⟩:=sc
    obtain ⟨u,uk,ut⟩:=tc
    obtain ⟨j',lam',k',sl',sc',tc'⟩:=rows i' S' T' is' it'
    obtain ⟨t',tj',ts'⟩:=sc'
    obtain ⟨u',uk',ut'⟩:=tc'
    obtain ⟨xs,yt⟩:=(read rr sp (packets i S T C is it ic)).mp hit
    obtain ⟨xs',yt'⟩:=(read rr sp (packets i' S' T' C' is' it' ic')).mp hit'
    obtain rfl:=menu.disjoint rho j j' t t' S S' x tj tj' ts ts' xr xs xs'
    obtain ⟨a,ia,ajk,jl⟩:=sl
    obtain ⟨a',ia',ajk',jl'⟩:=sl'
    obtain rfl:=hf.1.2 _ _ _ jl jl'
    obtain rfl:=menu.disjoint lam k k' u u' T T' y uk uk' ut ut' yr yt yt'
    obtain rfl:=kpair_unique_l M Z.1 ajk ajk'
    exact bb.1.2 _ _ _ ia ia'
#print axioms pruned_menu_disjoint_codes
end UltimateL.RouteCol
