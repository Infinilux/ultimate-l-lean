import ColumnVpPrikryFormulaRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryOutsidePick / prikryOutsidePick_m (O g α H y) in M using J,Z,Z.1 :=
  ⟪y⊆α ∧ y∉H ∧ ∃ b q,kpair0_sat_l(b,O,g) ∧ Ob_eval_d(q,b,y)∧
    ∀r∈q,∀z,z⊆α→z∉H→¬Ob_eval_d(r,b,z)⟫
set_predicate PrikryOutsideBit / prikryOutsideBit_m (i O g α H) in M using Z,J,Z.1 :=
  ⟪∃ y,PrikryOutsidePick(O,g,α,H,y)∧i∈y⟫

theorem prikry_outside_pick {O g α H : M.Domain}
    (bad : ∃y,M.MemberSubset y α∧¬M.mem y H∧∃ b,KPair_d M b O g∧Ob_d b y) :
    ∃ y,PrikryOutsidePick Z O g α H y := by
  obtain ⟨y,ys,yh,b,pair,ob⟩ := bad
  obtainₛ Y,pY := ⟪𝒫(α)⟫
  obtainₛ E,er := ⟪{g,g}⟫
  obtainₛ W,wW := ⟪E∪Y⟫
  obtainₛ P,_rel,pr := ⟪d,z∈W | d=g∧z∈Y∧z∉H⟫ using J
  have gw : M.mem g W := (wW g).mpr (.inl ((er g).mpr (.inl rfl)))
  have yy := (pY y).mpr ys
  obtain ⟨z,zY,gz,c,q,cp,qz,least⟩ := degree_od_pick Z (S:=O) (P:=P) (Y:=Y) (d:=g)
    ⟨y,yy,(pr g y).mpr ⟨gw,(wW y).mpr (.inr yy),rfl,yy,yh⟩,b,pair,ob⟩
  refine ⟨z,(pY z).mp zY,((pr g z).mp gz).2.2.2.2,c,q,cp,qz,?_⟩
  intro r rq u us uh ru
  have uy := (pY u).mpr us
  exact least r rq u uy ((pr g u).mpr ⟨gw,(wW u).mpr (.inr uy),rfl,uy,uh⟩) ru

theorem prikry_outside_unique {O g α H y z : M.Domain}
    (hy : PrikryOutsidePick Z O g α H y) (hz : PrikryOutsidePick Z O g α H z) : y=z := by
  obtain ⟨ys,yn,b,q,pair,qy,least⟩ := hy
  obtain ⟨zs,zn,c,r,pair',rz,least'⟩ := hz
  obtain rfl := kpair_unique_l M Z.1 pair pair'
  have oq : M.IsOrdinal q := qy.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  have or : M.IsOrdinal r := rz.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
  · exact ob_eval_unique_l J Z qy (eq.symm ▸ rz)
  · exact (least' q lt y ys yn qy).elim
  · exact (least r gt z zs zn rz).elim

noncomputable def prikryOutsideFormula : Formula 1 5 := prikryOutsideBit_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

theorem prikryOutsideFormula_closed : prikryOutsideFormula.FreeClosed := by
  simp -implicitDefEqProofs [prikryOutsideFormula,prikryOutsideBit_m,prikryOutsidePick_m,Definitional.Formula.FreeClosed]

include Z in
theorem prikryOutsideFormula_read (e : Env M 5) : Formula.satisfies e prikryOutsideFormula↔
    PrikryOutsideBit Z (e.bound 0) (e.bound 1) (e.bound 2) (e.bound 3) (e.bound 4) :=
  prikryOutsideBit_sat_l Z e (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

#print axioms prikry_outside_pick
#print axioms prikry_outside_unique
#print axioms prikryOutsideFormula_closed
end UltimateL.RouteCol
