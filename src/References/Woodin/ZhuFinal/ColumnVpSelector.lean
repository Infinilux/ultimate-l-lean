import ColumnVpNeed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpSelectOK / vpSelectOK_m (w C B L z E T y play h tu td te tv a k) in M using Z,J :=
  ⟪∀ t ∈ w,∀ i ∈ w,∀ j ∈ w,NatTriple(t,i,j,a) →
    VpNeed(C,B,L,z,E,T,y,play,h,tu,td,te,tv,t,i,j,k)⟫

include Z in
theorem vp_witness_selector {w Q C B L z E T y play h P H tu td te tv : M.Domain}
    (hw : M.IsOmega w) (pf : M.IsSetFunctionFromTo J play w Q) (hf : M.IsSetFunctionFromTo J h w w)
    (yf : M.IsSetFunctionFromTo J y w w) (pr : VpPlayRange (M:=M) w play P)
    (enum : ∀ p,M.mem p H ↔ ∃ i,M.mem i w ∧ VpHEntry (M:=M) play h i p)
    (filt : VpInducedFilter (M:=M) C L z P H)
    (dense : ∀ p,M.mem p B → M.mem p P → ∃ q,M.mem q H ∧ Rd_entry_d p q E)
    (digit : ∀ a,M.mem a y ↔ ∃ p,M.mem p H ∧ Rd_entry_d p a T)
    (distinct : tu≠td ∧ tu≠te ∧ tu≠tv ∧ td≠te ∧ td≠tv ∧ te≠tv) :
    ∃ s,M.IsSetFunctionFromTo J s w w ∧
      ∀ a k,Rd_entry_d a k s → VpSelectOK Z w C B L z E T y play h tu td te tv a k := by
  have total a : ∃ k,M.mem k w ∧ VpSelectOK Z w C B L z E T y play h tu td te tv a k := by
    by_cases code : ∃ t,M.mem t w ∧ ∃ i,M.mem i w ∧ ∃ j,M.mem j w ∧ NatTriple Z t i j a
    · obtain ⟨t,tw,i,iw,j,jw,ij⟩ := code
      obtain ⟨k,kw,need⟩ := vp_need_exists Z hw pf hf yf pr enum filt dense digit iw jw distinct (t:=t)
      refine ⟨k,kw,?_⟩
      intro t' tw' i' iw' j' jw' ij'
      obtain ⟨rfl,rfl,rfl⟩ := nat_triple_injective Z ij ij'
      exact need
    · obtain ⟨o,_,ow⟩ := hw.1.1
      exact ⟨o,ow,fun t tw i iw j jw ij=>(code ⟨t,tw,i,iw,j,jw,ij⟩).elim⟩
  obtainₛ (point) s,sf,sr := ⟪a ∈ w ↦ k ∈ w |
    k ∈ w ∧ VpSelectOK(w,C,B,L,z,E,T,y,play,h,tu,td,te,tv,a,k) ∧
    ∀ r ∈ w,VpSelectOK(w,C,B,L,z,E,T,y,play,h,tu,td,te,tv,a,r) → ¬ r ∈ k⟫ using J
  case total =>
    intro a aw
    obtainₛ D,dr := ⟪k ∈ w | VpSelectOK(w,C,B,L,z,E,T,y,play,h,tu,td,te,tv,a,k)⟫
    obtain ⟨k,kw,need⟩ := total a
    obtain ⟨m,md,min'⟩ := (hw.isOrdinal K).wellOrder.least D (fun r rd=>((dr r).mp rd).1)
      ⟨k,(dr k).mpr ⟨kw,need⟩⟩
    exact ⟨m,((dr m).mp md).1,((dr m).mp md).2,fun r rw ok rm=>by
      rcases min' r ((dr r).mpr ⟨rw,ok⟩) with eq|mr
      · have eq' := Z.1.eq_of_same_members m r eq
        exact (hw.isOrdinal K).wellOrder.linear.irrefl r rw (eq' ▸ rm)
      · have mw := ((dr m).mp md).1
        exact (hw.isOrdinal K).wellOrder.linear.irrefl r rw ((hw.isOrdinal K).wellOrder.linear.trans r rw m mw r rw rm mr)⟩
  case unique =>
    intro a aw k r ⟨kw,ok,min'⟩ ⟨rw,ok',min''⟩
    rcases (hw.isOrdinal K).wellOrder.linear.compare k kw r rw with eq|lt|gt
    · exact Z.1.eq_of_same_members _ _ eq
    · exact (min'' k kw ok lt).elim
    · exact (min' r rw ok' gt).elim
  exact ⟨s,sf,fun a k ak=>((sr a k).mp ak).2.2.1⟩
#print axioms vp_witness_selector
end UltimateL.RouteCol
