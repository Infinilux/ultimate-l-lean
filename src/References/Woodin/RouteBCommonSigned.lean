import RouteBAlphabet
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.DependentChoice

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Descriptive InnerModel
open YesMetaZFC.SetTheory.LargeCardinal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w R W P Q H z i T U : M.Domain}

/-- W is the actual real membership table. Both signs concern the same
row i, and all reals (not just those deemed valid chart names). -/
set_predicate SignedAt / signedAt_m (w R W i Q H T U) in M using Z, Z.1, I :=
  ⟪Tree_d(H,T) ∧ Tree_d(H,U) ∧
    (∀ x ∈ R, tp_projection_sat_l(w,w,Q,H,T,x) ↔ rd_entry0_sat_l(i,x,W)) ∧
    (∀ x ∈ R, tp_projection_sat_l(w,w,Q,H,U,x) ↔ ¬ rd_entry0_sat_l(i,x,W))⟫

set_predicate SignedOn / signedOn_m (w R W i P) in M using Z, Z.1, I :=
  ⟪Formula.satisfies_isOrdinal_iff(P) ∧ ∃ Q H T U,
    Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧ fseq_space_sat_l(w,Q,H) ∧
    SignedAt(w,R,W,i,Q,H,T,U)⟫

/-- A row supplied with separate ordinal alphabets for the positive
and negative signs has a common ordinal alphabet, literally the larger. -/
theorem signed_row_same_alphabet {P' Q' H' : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal P) (op' : M.IsOrdinal P')
    (prod : M.IsCartesianProduct I Q w P) (prod' : M.IsCartesianProduct I Q' w P')
    (space : Fseq_space_d I w Q H) (space' : Fseq_space_d I w Q' H')
    (tt : Tree_d H T) (uu : Tree_d H' U)
    (yes : ∀ x, M.mem x R → (Tp_projection_d I w w Q H T x ↔ Rd_entry_d i x W))
    (no : ∀ x, M.mem x R → (Tp_projection_d I w w Q' H' U x ↔ ¬ Rd_entry_d i x W)) :
    ∃ a, SignedOn Z w R W i a := by
  have small (le : M.MemberSubset P P') : SignedOn Z w R W i P' := by
    have sub := product_alphabet_inclusion Z prod prod' le
    exact ⟨op',Q',H',T,U,prod',space',enlarge_tree Z space space' sub tt,uu,
      fun x xr => (enlarged_projection_eq Z hw space space' sub tt).symm.trans (yes x xr),no⟩
  rcases KP.ordinal_trichotomy_l K op op' with eq|lt|gt
  · exact ⟨P',small (eq ▸ fun _ h => h)⟩
  · exact ⟨P',small (op'.transitive.memberSubset lt)⟩
  · have sub := product_alphabet_inclusion Z prod' prod (op.transitive.memberSubset gt)
    exact ⟨P,op,Q,H,T,U,prod,space,tt,enlarge_tree Z space' space sub uu,yes,
      fun x xr => (enlarged_projection_eq Z hw space' space sub uu).symm.trans (no x xr)⟩

/-- Choice-free collection of only ordinal alphabet bounds. Every row
is then enlarged to one common actual word space. -/
theorem common_signed_space (hw : M.IsOmega w)
    (each : ∀ i, M.mem i w → ∃ P, SignedOn Z w R W i P) :
    ∃ P Q H, M.IsOrdinal P ∧ M.IsCartesianProduct I Q w P ∧ Fseq_space_d I w Q H ∧
      ∀ i, M.mem i w → ∃ T U, SignedAt Z w R W i Q H T U := by
  let φ : BinarySchema 3 := ⟨closedₛ signedOn_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun j => [W,R,w].get j,fun _ => w⟩
  have sat i p : φ.denote ρ i p ↔ SignedOn Z w R W i p := by
    simp only [φ,schema_read,signedOn_sat_l Z]
    rfl
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ w (fun i iw => by
    obtain ⟨p,h⟩ := each i iw
    exact ⟨p,(sat i p).mpr h⟩)
  obtain ⟨p,op,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  obtain ⟨q,prod⟩ := ZF.exists_cartesianProduct Z I w p
  obtain ⟨h,space⟩ := ZF.fseq_space_exists_l I Z hw q
  refine ⟨p,q,h,op,prod,space,?_⟩
  intro i iw
  obtain ⟨a,ab,row⟩ := collect i iw
  obtain ⟨oa,Q,H,T,U,pr,fs,tt,uu,yes,no⟩ := (sat i a).mp row
  have sub := product_alphabet_inclusion Z pr prod (fun b ba => bound a ab b ba (oa.mem ba))
  exact ⟨T,U,enlarge_tree Z fs space sub tt,enlarge_tree Z fs space sub uu,
    fun x xr => (enlarged_projection_eq Z hw fs space sub tt).symm.trans (yes x xr),
    fun x xr => (enlarged_projection_eq Z hw fs space sub uu).symm.trans (no x xr)⟩

#print axioms signed_row_same_alphabet
#print axioms common_signed_space
end UltimateL.HODSeat.RouteB

