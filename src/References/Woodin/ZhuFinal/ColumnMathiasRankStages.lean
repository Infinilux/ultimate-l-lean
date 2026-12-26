import UBOrdinalAttractorFixed
import ColumnPowerCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate ChoiceNext / choiceNext_m (E t q s) in M :=
  ⟪∃ p,kpair0_sat_l(p,t,q) ∧ rd_entry0_sat_l(p,s,E)⟫

set_predicate LargeOld / largeOld_m (F X U E G a t) in M using Z.1 :=
  ⟪∃ A ∈ U,∀ q,q ∈ A ↔ q ∈ X ∧ ∃ s ∈ F,ChoiceNext(E,t,q,s) ∧ AttrOld(G,a,s)⟫

set_predicate LargeStep / largeStep_m (F X U E B G a C) in M using Z.1 :=
  ⟪∀ t,t ∈ C ↔ t ∈ F ∧ (t ∈ B ∨ AttrOld(G,a,t) ∨ LargeOld(F,X,U,E,G,a,t))⟫

include Z in
theorem large_attractor_stages {F X U E B H : M.Domain} (oH : M.IsOrdinal H) :
    ∃ P G,M.IsPowerSetOf P F ∧ M.IsSetFunctionFromTo J G H P ∧
      ∀ a C,Rd_entry_d a C G → LargeStep (M:=M) F X U E B G a C := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨R,wf,edge⟩ := wf_membership_l Z H
  let φ : BinarySchema 6 := ⟨closedₛ largeStep_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[B,E,U,X,F].get i,fun _=>F⟩
  have sat G a C : φ.denote (ρ.push G) a C ↔ LargeStep (M:=M) F X U E B G a C := by
    exact largeStep_sat_l Z (((ρ.push G).push a).push C) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ht a G (aH : M.mem a H) (fn : M.IsSetFunction J G)
      (ready : ∀ b,M.mem b H → Rd_entry_d b a R → ∃ d,M.mem d P ∧ Rd_entry_d b d G) :
      ∃ C,M.mem C P ∧ φ.denote (ρ.push G) a C := by
    obtainₛ C,cut := ⟪t ∈ F | t ∈ B ∨ AttrOld(G,a,t) ∨ LargeOld(F,X,U,E,G,a,t)⟫
    exact ⟨C,(pow C).mpr (fun t tc=>((cut t).mp tc).1),(sat G a C).mpr cut⟩
  have hu a G D C C' (aH : M.mem a H) (fg : M.IsSetFunction J G) (fd : M.IsSetFunction J D)
      (agree : ∀ b v,M.mem b H → Rd_entry_d b a R → (Rd_entry_d b v G ↔ Rd_entry_d b v D))
      (hc : φ.denote (ρ.push G) a C) (hd : φ.denote (ρ.push D) a C') : C=C' := by
    have old x : AttrOld (M:=M) G a x ↔ AttrOld (M:=M) D a x := by
      refine exists_congr fun b=>and_congr_right fun ba=>exists_congr fun v=>and_congr ?_ Iff.rfl
      have bH := oH.transitive a aH b ba
      exact agree b v bH ((edge b a).mpr ⟨bH,aH,ba⟩)
    have large t : LargeOld (M:=M) F X U E G a t ↔ LargeOld (M:=M) F X U E D a t := by
      refine exists_congr fun A=>and_congr_right fun au=>forall_congr' fun q=>iff_congr Iff.rfl ?_
      exact and_congr Iff.rfl (exists_congr fun s=>and_congr Iff.rfl (and_congr Iff.rfl (old s)))
    exact Z.1.eq_of_same_members C C' fun t=>
      ((sat G a C).mp hc t).trans
        ((and_congr Iff.rfl (or_congr Iff.rfl (or_congr (old t) (large t)))).trans ((sat D a C').mp hd t).symm)
  obtain ⟨G,fn,law⟩ := wf_bounded_recursion_l J ht hu Z wf
  exact ⟨P,G,pow,fn,fun a C ac=>(sat G a C).mp (law a C ac)⟩

#print axioms large_attractor_stages
end UltimateL.RouteCol
