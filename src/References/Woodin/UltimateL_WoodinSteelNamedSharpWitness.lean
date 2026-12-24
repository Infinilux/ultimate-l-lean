import UltimateL_WoodinSteelNamedSharpCondensation
import YesMetaZFC.Model.SetTheory.EM.RelativeWitness
/-! Tarski--Vaught with a named transitive Jensen seed. The ordinal of a
definition is not presumed to be in the hull: we choose the least ordinal
letting *some* finite seed tuple witness the original existential formula. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section
variable (J : kpair_convention_l.Interpretation M) {n : Nat} (φ : UnarySchema n)
set_predicate SeedOrdinalSearch / seedOrdinalSearch_m (v:assign[n] S q) in M using J, φ
    satisfies seedOrdinalSearch_read_l :=
  ⟪∃ s p x, Oa_seq_d(S,s) ∧ kpair0_sat_l(p,S,s) ∧ Ob_eval_d(q,p,x) ∧ pred_sat_l(v,x)⟫
variable (K0 : M.Models KP)
set_predicate SeedOrdinalLeast / seedOrdinalLeast_m (v:assign[n] S q) in M using J, φ,K0,K0.1 :=
  ⟪KP.ord0_sat_l(q) ∧ SeedOrdinalSearch(v,S,q) ∧ (∀ b, b ∈ q → ¬SeedOrdinalSearch(v,S,b))⟫
end

/-- Closure under single-valued definable operations, not existential elementarity. -/
def UniqueClosed (P : M.Domain → Prop) : Prop :=
  ∀ {n} (φ : UnarySchema n) (ρ : Env M n) x, (∀ i, P (ρ.bound i)) → (∀ y, φ.denote ρ y ↔ y=x) → P x

include Z in
set_option maxHeartbeats 1600000 in
theorem seed_ordinal_witness {n} (φ : UnarySchema n) (ρ : Env M n) {S : M.Domain}
    (P : M.Domain → Prop) (dcl : UniqueClosed P) (sp : P S)
    (fins : ∀ s, Oa_seq_d S s → P s)
    (construct : ∀ x, La_d S x) (yes : ∃ x, φ.denote ρ x)
    (ps : ∀ i, P (ρ.bound i)) : ∃ x, φ.denote ρ x ∧ P x := by
  let τ := ρ.push S
  let v (i : Fin n) : Term (n+1+1) := .bound ⟨i.val+2,by omega⟩
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[seedOrdinalSearch_m_freeClosed φ v _ _ (fun _ => rfl) rfl rfl] seedOrdinalSearch_m φ v (.bound 1) .newest }
  let Q q := ∃ s p x, Oa_seq_d S s ∧ KPair_d M p S s ∧ Ob_eval_d I q p x ∧ φ.denote ρ x
  have read q : ψ.denote τ q ↔ Q q := by
    apply (UnarySchema.read_open _ _ τ q).trans
    exact seedOrdinalSearch_read_l I φ Z.1 (τ.push q) v (.bound 1) .newest
  obtain ⟨x,hx⟩ := yes
  obtain ⟨α,U,⟨o,lev⟩,xu⟩ := construct x
  have op := ja_op_l Z o (oa_parameter_l Z true S) (fun _ => op_member_l Z) lev x xu
  obtain ⟨p,⟨s,fs,pa⟩,ob⟩ := op
  obtain ⟨q,val⟩ := (ob_code_l I Z).mp ob
  have oq := val.elim fun _ t => od_eval_ordinal_l I Z t.1
  obtain ⟨q',oq',hit,lower⟩ := ZF.ordinal_min_l Z ψ τ oq ((read q).mpr ⟨s,p,x,fs,pa,val,hx⟩)
  let χ : UnarySchema (n+1) := {
    code := closedₛ[seedOrdinalLeast_m_freeClosed φ v _ _ (fun _ => rfl) rfl rfl] seedOrdinalLeast_m φ v (.bound 1) .newest }
  have least b : χ.denote τ b ↔ M.IsOrdinal b ∧ Q b ∧ ∀ c, M.mem c b → ¬Q c := by
    apply (UnarySchema.read_open _ _ τ b).trans
    exact seedOrdinalLeast_sat_l I φ K (τ.push b) v (.bound 1) .newest
  have pq := dcl χ τ q' (Fin.cases sp ps) (fun b => (least b).trans ⟨fun ⟨ob,hb,lb⟩ => by
    rcases KP.ordinal_trichotomy_l K ob oq' with eq|lt|gt
    · exact eq
    · exact (lower b lt ((read b).mpr hb)).elim
    · exact (lb q' gt ((read q').mp hit)).elim,fun eq => by
    subst b
    exact ⟨oq',(read q').mp hit,fun c hc cp => lower c hc ((read c).mpr cp)⟩⟩)
  obtain ⟨s',p',x',fs',pa',val',hx'⟩ := (read q').mp hit
  let pairφ : UnarySchema 2 := ⟨closedₛ kpair0_m .newest (.bound 1) (.bound 2)⟩
  let ν : Env M 2 := ⟨Fin.cases S (fun _ => s'),fun _ => S⟩
  have pp := dcl pairφ ν p' (Fin.cases sp (fun _ => fins _ fs')) (fun y => by
    apply (UnarySchema.read_open _ _ ν y).trans
    exact (kpair0_sat_l Z.1 (ν.push y) .newest (.bound 1) (.bound 2)).trans ⟨fun py => kpair_unique_l M Z.1 py pa',fun eq => eq.symm ▸ pa'⟩)
  let evφ : UnarySchema 2 := ⟨closedₛ ob_eval_m (.bound 1) (.bound 2) .newest⟩
  let η : Env M 2 := ⟨Fin.cases q' (fun _ => p'),fun _ => S⟩
  exact ⟨x',hx',dcl evφ η x' (Fin.cases pq (fun _ => pp)) (fun y => by
    apply (UnarySchema.read_open _ _ η y).trans
    exact (ob_eval_sat_l I Z.1 (η.push y) (.bound 1) (.bound 2) .newest).trans ⟨fun vy => ob_eval_unique_l I Z vy val',fun eq => eq.symm ▸ val'⟩)⟩

#print axioms seed_ordinal_witness
end UltimateL.Intro.RankMarker.SteelCaseTwo
