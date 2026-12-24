import UltimateL_WoodinGHWoodinGenericJoin
import UltimateL_WoodinGHWoodinMarkedTruth

/-! The single Boolean truth value in Woodin (7.1) ↔ (7.2).
The top condition, the generic name, all checks, the definable set of
forcing conditions and its native supremum are chosen before any
generic filter. The result is therefore simultaneous for all generics. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal BooleanZF
universe u
variable {N : Structure.{u}} (V : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 2300000

include V in
private theorem force_family (B O z : N.Domain) {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed)
    (τ : Fin n → N.Domain) :
    ∃ A, ∀ q, N.mem q A ↔ N.mem q B ∧ Forces_d N B O z φ ⟨τ,fun _ => B⟩ q := by
  let a : Fin (n+3) → N.Domain := Fin.cases B (Fin.cases O (Fin.cases z τ))
  let ρ : Env N (n+3) := ⟨a,fun _ => B⟩
  let t : Fin n → Term ((n+3)+1) := fun j => .bound j.succ.succ.succ.succ
  let ψ : UnarySchema (n+3) := ⟨Definitional.ClosedFormula.of_open
    (force_at_m φ t (.bound 1) (.bound 2) (.bound 3) (.bound 0))
    (force_at_closed_l _ _ _ _ _ _ fc (fun _ => rfl) rfl rfl rfl rfl)⟩
  obtain ⟨A,sa⟩ := ZF.separation_exists_d V ψ ρ B
  refine ⟨A,fun q => (sa q).trans (and_congr_right fun _ => ?_)⟩
  simp only [ψ,schema_eval,Definitional.ClosedFormula.erase_of_open]
  exact force_closed_read_l V.1 ⟨φ,fc⟩ (ρ.push q) t (.bound 1) (.bound 2) (.bound 3) (.bound 0) (.bound 1)

theorem marked_boolean_value {B O z : N.Domain} (alg : Cba_d I B O z)
    {n : Nat} (φ : Formula 1 (n+1)) (fc : φ.FreeClosed) (v : Fin n → N.Domain) :
    ∃ b, N.mem b B ∧ ∀ G : N.Domain → Prop, Generic_d N B O z G →
      (G b ↔ MarkedTruth V B O z G φ v) := by
  classical
  obtain ⟨top,tr⟩ := alg.sup B (fun _ h => h)
  obtain ⟨γ,gn⟩ := gname_exists_l V tr.1
  obtain ⟨t,ch,named⟩ := check_env_l V tr.1 v
  let τ : Fin (n+1) → N.Domain := Fin.cases γ t.bound
  have names : ∀ i, Name_d N B (τ i) := Fin.cases gn.1 (fun j => named (.bound j))
  obtain ⟨A,sa⟩ := force_family V B O z φ fc τ
  have sub : N.MemberSubset A B := fun q qa => ((sa q).mp qa).1
  obtain ⟨b,bs⟩ := alg.sup A sub
  refine ⟨b,bs.1,fun G gen => ?_⟩
  obtain ⟨p,pg⟩ := gen.inhabited
  have tg := gen.upward p top pg tr.1 (tr.2.1 p (gen.proper p pg).1)
  have ord := cond_order_l N V.1 (KP.exists_pair (ZF.modelsKP V)) alg.toBoolean_d
  have law := marked_truth_names V ord gen tg gn φ fc v t.bound ch
  apply (generic_join V alg sub bs gen).trans
  apply Iff.trans _ law.symm
  constructor
  · rintro ⟨q,qa,qg⟩
    have values (j) := name_value_l (R:=O) (z:=z) (U:=G) (names j)
    let η : Env (extension_l N V B O z G) (n+1) := ⟨fun j => (values j).choose,fun _ => (values 0).choose⟩
    have eq (j) := (values j).choose_spec
    exact ⟨η,eq,(forcing_closed_truth_l V ord gen φ fc ⟨τ,fun _ => B⟩ η eq).mp ⟨q,qg,((sa q).mp qa).2⟩⟩
  · rintro ⟨η,values,h⟩
    obtain ⟨q,qg,hq⟩ := (forcing_closed_truth_l V ord gen φ fc ⟨τ,fun _ => B⟩ η values).mpr h
    exact ⟨q,(sa q).mpr ⟨(gen.proper q qg).1,hq⟩,qg⟩

#print axioms marked_boolean_value
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
