import ColumnPrikryPureDecision
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_decision_set_exists {w F X U P L : M.Domain} {n : Nat}
    (O : Cond_order_d M P L P)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ : Env M n)
    (names : ∀ i,Name_d M P (ρ.bound i)) :
    ∃ D,PrikryDecisionSet Z w F X U D ∧ ∀ p,M.mem p D ↔ M.mem p P ∧ Forces_d M P L P φ ρ p := by
  let χ : UnarySchema (n+3) := ⟨closedₛ[force_code_closed_l φ cl] force_code_m φ⟩
  let η := ((ρ.push P).push L).push P
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z χ η P
  have eq p : M.mem p D ↔ M.mem p P ∧ Forces_d M P L P φ ρ p := by
    simpa only [χ,η,schema_read,Forces_d,Code_d,fenv_l] using dr p
  have reg := forces_closed_regular_l O Z φ cl ρ names
  refine ⟨D,⟨?_,?_⟩,eq⟩
  · intro p q pcond qd pq
    have pp := (pc p).mpr pcond
    obtain ⟨qq,fq⟩ := (eq q).mp qd
    exact (eq p).mpr ⟨pp,reg.1 q p qq ⟨pp,fun he=>KP.mem_irrefl_d K P (he ▸ pp),(order p q).mpr ⟨pp,qq,pq⟩⟩ fq⟩
  · intro p pcond dense
    have pp := (pc p).mpr pcond
    have pn : p≠P := fun he=>KP.mem_irrefl_d K P (he ▸ pp)
    apply (eq p).mpr
    refine ⟨pp,reg.2 p pp pn ?_⟩
    intro r rp
    obtain ⟨q,qd,qr⟩ := dense r ((pc r).mp rp.1) ((order r p).mp rp.2.2).2.2
    obtain ⟨qq,fq⟩ := (eq q).mp qd
    exact ⟨q,⟨qq,fun he=>KP.mem_irrefl_d K P (he ▸ qq),(order q r).mpr ⟨qq,rp.1,qr⟩⟩,fq⟩

include Z in
theorem prikry_formula_pure {w F X U P L t C : M.Domain} {n : Nat}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (O : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ : Env M n)
    (names : ∀ i,Name_d M P (ρ.bound i)) :
    ∃ W p,MathiasTree Z w F X U t W ∧ M.MemberSubset W C ∧ KPair_d M p t W ∧
      (Forces_d M P L P φ ρ p ∨ Forces_d M P L P (.neg φ) ρ p) := by
  obtain ⟨D0,d0,eq0⟩ := prikry_decision_set_exists Z O pc order φ cl ρ names
  obtain ⟨D1,d1,eq1⟩ := prikry_decision_set_exists Z O pc order (.neg φ) cl ρ names
  have dense p (pc' : MathiasCondition Z w F X U p) :
      ∃ q,MathiasCondition Z w F X U q ∧ MathiasOrder (M:=M) q p ∧
        (M.mem q D0 ∨ M.mem q D1) := by
    have pp := (pc p).mpr pc'
    by_cases ex : ∃ q,Below_d M P L P q p ∧ Forces_d M P L P φ ρ q
    · obtain ⟨q,qp,hq⟩ := ex
      exact ⟨q,(pc q).mp qp.1,((order q p).mp qp.2.2).2.2,.inl ((eq0 q).mpr ⟨qp.1,hq⟩)⟩
    · have neg := (forces_neg_l Z.1 φ ρ p).mpr (fun q qp hq=>ex ⟨q,qp,hq⟩)
      exact ⟨p,pc',((order p p).mp (O.refl p pp)).2.2,.inr ((eq1 p).mpr ⟨pp,neg⟩)⟩
  rcases prikry_pure_decision Z hw space ult ct d0 d1 dense with h|h
  · obtain ⟨p,pd,W,wp,wt,wc⟩ := h
    exact ⟨W,p,wt,wc,wp,.inl ((eq0 p).mp pd).2⟩
  · obtain ⟨p,pd,W,wp,wt,wc⟩ := h
    exact ⟨W,p,wt,wc,wp,.inr ((eq1 p).mp pd).2⟩
#print axioms prikry_formula_pure
end UltimateL.RouteCol
