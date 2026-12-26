import ColumnActualPositiveTraceCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate FixedODPick / fixedODPick_m (p P Y d y) in M using J,Z.1 :=
  ⟪y ∈ Y ∧ rd_entry0_sat_l(d,y,P) ∧ ∃ q,
    Ob_eval_d(q,p,y) ∧ ∀r∈q,∀ z∈Y,rd_entry0_sat_l(d,z,P)→¬ Ob_eval_d(r,p,z)⟫

theorem fixed_od_pick {p P Y d : M.Domain}
    (witness : ∃ y,M.mem y Y ∧ Rd_entry_d d y P ∧ Ob_d p y) :
    ∃ y,FixedODPick Z p P Y d y := by
  obtain ⟨y,yY,dy,od⟩ := witness
  obtain ⟨q,code⟩ := (ob_code_l J Z).mp od
  have ord : M.IsOrdinal q := code.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  let ρ : Env M 4 := ⟨fun i=>[Y,d,P,p].get i,fun _=>p⟩
  let φ : UnarySchema 4 := ⟨closedₛ Formula.existsMem (.bound 1)
    (.conj (rd_entry0_m (.bound 3) .newest (.bound 4))
      (ob_eval_m (.bound 1) (.bound 5) .newest))⟩
  have read r : φ.denote ρ r ↔ ∃ a,M.mem a Y ∧ Rd_entry_d d a P ∧ Ob_eval_d J r p a := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,
      ob_eval_sat_l J Z.1]; rfl
  obtain ⟨r,_,rr,least⟩ := ZF.ordinal_min_l Z φ ρ ord ((read q).mpr ⟨y,yY,dy,code⟩)
  obtain ⟨a,aY,da,ra⟩ := (read r).mp rr
  exact ⟨a,aY,da,r,ra,fun z zr b bY db bz=>least z zr ((read z).mpr ⟨b,bY,db,bz⟩)⟩

theorem fixed_od_pick_unique {p P Y d a b : M.Domain}
    (ha : FixedODPick Z p P Y d a) (hb : FixedODPick Z p P Y d b) : a=b := by
  obtain ⟨aY,da,q,qa,ma⟩ := ha
  obtain ⟨bY,db,r,rb,mb⟩ := hb
  have oq : M.IsOrdinal q := qa.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  have or : M.IsOrdinal r := rb.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
  · exact ob_eval_unique_l J Z qa (eq.symm ▸ rb)
  · exact (mb q lt a aY da qa).elim
  · exact (ma r gt b bY db rb).elim

theorem fixed_od_uniformize {p P D Y : M.Domain}
    (witness : ∀ d,M.mem d D→∃ y,M.mem y Y ∧ Rd_entry_d d y P ∧ Ob_d p y) :
    ∃ F,M.IsSetFunctionFromTo J F D Y ∧ ∀d y,Rd_entry_d d y F→Rd_entry_d d y P := by
  obtainₛ (point) F,ff,read := ⟪d∈D ↦ y∈Y | FixedODPick(p,P,Y,d,y)⟫ using J
  case value =>
    intro d dd
    obtain ⟨y,pick⟩ := fixed_od_pick Z (witness d dd)
    exact ⟨y,pick.1,pick,fun b hb=>fixed_od_pick_unique Z pick hb⟩
  exact ⟨F,ff,fun d y dy=>((read d y).mp dy).2.2.1⟩

#print axioms fixed_od_uniformize
end UltimateL.RouteCol
