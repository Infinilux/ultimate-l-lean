import UltimateL_TowerInterpretation

/-! A single question with four checked parameters and one real name.
The ground set, the selected set, and the ordinal defining it do not
occur as parameters in the question. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

section Query
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate ReadTree / readTree_m (w Y F T x R Γ B A) in M using I, Z.1 :=
  ⟪baire_sat_l(w,R) ∧ topGamma_sat_l(w,R,Γ) ∧
    (∀ z, z ∈ R → (z ∈ B ↔ tp_projection_sat_l(w,w,Y,F,T,z))) ∧ x ∈ A⟫

def slots (k : Fin 5) : Term 10 :=
  [.bound 0,.bound 1,.bound 2,.bound 3,.bound 4].get k

noncomputable def query : Formula 1 5 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.conj
    (readTree_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (markedFormula.bind slots))))))

theorem query_closed : query.FreeClosed :=
  ⟨readTree_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed slots
      (show ∀ i, (slots i).freeSupport = [] from Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))) _).mpr marked_closed⟩

include Z in
theorem query_sat (ρ : Env M 5) :
    Formula.satisfies ρ query ↔ ∃ S A B Γ R,
    ReadTree Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) R Γ B A ∧
      Marked (M := M) R Γ B A S := by
  simp only [query,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    readTree_sat_l Z,Formula.satisfies_bind]
  refine exists_congr fun s => exists_congr fun a => exists_congr fun b =>
    exists_congr fun g => exists_congr fun r => and_congr Iff.rfl ?_
  exact Formula.closed_env_l markedFormula marked_closed (funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

end Query

section Correct
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem query_iff (ρ : Env M 5) {R Γ B A S : M.Domain}
    (real : Baire_d I (ρ.bound 0) R) (good : TopGamma (M := M) (ρ.bound 0) R Γ)
    (proj : ∀ z, M.mem z R → (M.mem z B ↔
      Tp_projection_d I (ρ.bound 0) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) z))
    (sel : Marked (M := M) R Γ B A S) :
    Formula.satisfies ρ query ↔ M.mem (ρ.bound 4) A := by
  rw [query_sat Z]
  refine ⟨?_, fun h => ⟨S,A,B,Γ,R,⟨real,good,proj,h⟩,sel⟩⟩
  rintro ⟨s,d,b,g,r,⟨hr,hg,hp,hx⟩,hs⟩
  obtain rfl := baire_unique_l I Z.1 real hr
  obtain rfl := Z.1.eq_of_same_members Γ g fun y => (good y).trans (hg y).symm
  have sub := ((good B).mp (marked_inputs Z sel).2.1).1
  have sub' := ((good b).mp (marked_inputs Z hs).2.1).1
  obtain rfl := Z.1.eq_of_same_members B b fun z =>
    ⟨fun h => (hp z (sub z h)).mpr ((proj z (sub z h)).mp h),
     fun h => (proj z (sub' z h)).mpr ((hp z (sub' z h)).mp h)⟩
  exact (marked_unique Z hs sel) ▸ hx

end Correct

variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

variable {R Γ B A σ H Y F T S : c.M.Domain}
    (pair : GroundPair Z c.w R B H Y F T S)
    (cover : Cr_force_cover_d (M := c.M) w.P w.U c.w Y F T S)
    (pick : Marked (M := c.M) R Γ B A σ)
    (m : Match c w a.e (a.i.map (a.j R)) (a.i.map (a.j Γ)))
local_alias "D" => Collapse.extension c m.h
local_alias "k" => m.l.map

include pair cover pick in
theorem matched_query {x : E.Domain} {z : D.Domain}
    (same : m.e.map x = m.f.map z) :
    E.mem x (a.i.map (a.j A)) ↔ Formula.satisfies
      (⟨fun n => [k c.w,k Y,k F,k T,z].get n,fun _ => z⟩ : Env D 5) query := by
  obtain ⟨b,d,s,h,read,eq⟩ := matched_selection c w a pair cover pick m
  let zd := Collapse.zf c m.h
  have om := image_omega_kp_l k m.l.inj m.l.full Z (ZF.modelsKP zd) c.omega
  have sameω := m.realH.1.eq_l zd.1 om
  let ρ : Env D 5 := ⟨fun n => [k c.w,k Y,k F,k T,z].get n,fun _ => z⟩
  refine Iff.trans ?_ (query_iff zd ρ (R := m.RH) (Γ := m.ΓH)
    (show Baire_d _ (k c.w) m.RH from sameω ▸ m.realH)
    (show TopGamma (M := D) (k c.w) m.RH m.ΓH from sameω ▸ m.gammaH) read h).symm
  change _ ↔ D.mem z d
  rw [← m.e.mem,same,eq,m.f.mem]

end UltimateL.Intro.WeakCollapse
