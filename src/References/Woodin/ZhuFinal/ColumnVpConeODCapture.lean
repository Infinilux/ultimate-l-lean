import ColumnVpTagRecover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem vp_cone_od_capture {w R S o b : M.Domain}
    (real : Baire_d J w R) (ord : ∀q,M.mem q S→M.IsOrdinal q)
    (ow : M.mem o w) (bw : M.mem b w) (bo : b≠o)
    (capture : ∀ A,M.MemberSubset A R → ∃ c,M.mem c R ∧
      ∀ x d U a,M.mem x R → RelLe S c x →
      RelDegree R S x d → Seed (M:=M) S d U →
      (∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d U a) :
    ∃ c,M.mem c R∧∀x,M.mem x R→RelLe S c x→∀y,M.mem y R→∀p,
      KPair_d M p S x→(RelLe S y x↔Ob_d p y) := by
  obtain ⟨F,ff,bad⟩ := vp_bad_od_function Z (S:=S) real
  obtain ⟨L,H,clock⟩ := plain_clock_exists Z real.1
  obtain ⟨A,graph⟩ := tag_graph_exists Z w R L H o F
  obtain ⟨c,cr,cap⟩ := capture A (fun r ra=>((graph r).mp ra).1)
  obtain ⟨c',c'r,cc',lc'⟩ := rel_le_canonical_pair Z (S:=S) real cr ((real.2 L).mpr clock.left.1)
  obtain ⟨C,Cr,c'C,hC⟩ := rel_le_canonical_pair Z (S:=S) real c'r ((real.2 H).mpr clock.right.1)
  refine ⟨C,Cr,?_⟩
  intro x xr Cx y yr p pp
  obtain ⟨V,seed⟩ := seed_exists Z S x
  constructor
  · intro le
    exact relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pp y ((rel_le_seed Z seed).mp le)
  · intro od
    by_cases yes : RelLe S y x
    · exact yes
    · exfalso
      obtain ⟨z,zr,xz⟩ := ff.2.2 x xr
      obtain ⟨nz,_⟩ := bad x z xz ⟨y,yr,yes,p,pp,od⟩
      obtain ⟨d,deg⟩ := relative_degree Z R S x
      obtain ⟨U,factor⟩ := seed_exists Z S d
      obtainₛ a,ar := ⟪r∈A | r∈d⟫
      have au : La_d U a := cap x d U a xr (rel_le_trans Z cc' (rel_le_trans Z c'C Cx)) deg factor ar
      have av : La_d V a := (relative_degree_factor Z real xr seed deg factor a).mpr au
      have tr (r : M.Domain) : M.mem r a ↔ M.mem r A∧M.mem r R∧La_d V r := by
        exact (ar r).trans (and_congr Iff.rfl ((deg r).trans (and_congr Iff.rfl (rel_le_seed Z seed))))
      have lu := (rel_le_seed Z seed).mp (rel_le_trans Z lc' (rel_le_trans Z c'C Cx))
      have hu := (rel_le_seed Z seed).mp (rel_le_trans Z hC Cx)
      exact nz ((rel_le_seed Z seed).mpr (local_tag_recover Z real xr zr clock ow bw bo seed lu hu ff xz graph av tr))

#print axioms vp_cone_od_capture
end UltimateL.RouteCol
